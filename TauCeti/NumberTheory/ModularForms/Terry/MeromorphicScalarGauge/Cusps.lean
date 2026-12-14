/-
Copyright (c) 2026 Guojincheng Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guojincheng Yu
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.Terry.MeromorphicScalarGauge.LocalZeros

/-!
# Scalar gauges at cusps

This file treats a fixed-width Laurent gauge together with its actual convergence to a scalar on
the upper half-plane. Its product and inverse coefficients are derived from the native Hahn-series
operations. Finite principal parts carry explicit bounds; boundedness is deliberately not asserted.
-/

namespace ModularForm
namespace MeromorphicScalarGauge

@[expose] public noncomputable section

open Filter Function UpperHalfPlane
open scoped Manifold Topology

/-- A nonzero fixed-width Laurent series that actually converges to `g` near the cusp. -/
structure ConvergentLaurentGauge (h : ℝ) (g : ℍ → ℂ) where
  /-- The cusp width is positive. -/
  width_pos : 0 < h
  /-- The Laurent coefficient series. -/
  series : LaurentSeries ℂ
  /-- The series is not the zero series. -/
  series_ne_zero : series ≠ 0
  /-- The Laurent series converges to the supplied scalar sufficiently high in the cusp. -/
  eventually_hasSum : ∀ᶠ τ : ℍ in atImInfty,
    HasSum (fun n : ℤ ↦ series.coeff n * Periodic.qParam h τ ^ n) (g τ)
  /-- The actual Laurent expansion is absolutely summable sufficiently high in the cusp.  This is
  the analytic convergence datum needed for Cauchy products, not a formal Hahn-series premise. -/
  eventually_summable_norm : ∀ᶠ τ : ℍ in atImInfty,
    Summable (fun n : ℤ ↦ ‖series.coeff n * Periodic.qParam h τ ^ n‖)

/-- Coefficients of a product are the full finite Hahn antidiagonal convolution. -/
theorem laurentCoeff_mul (F G : LaurentSeries ℂ) (n : ℤ) :
    (F * G).coeff n =
      ∑ ij ∈ Finset.antidiagonal F.isPWO_support G.isPWO_support n,
        F.coeff ij.1 * G.coeff ij.2 :=
  HahnSeries.coeff_mul

/-- The coefficients of the inverse are determined by convolution with the original series. -/
theorem laurentCoeff_inv_convolution (F : LaurentSeries ℂ) (hF : F ≠ 0) (n : ℤ) :
    ∑ ij ∈ Finset.antidiagonal F.isPWO_support F⁻¹.isPWO_support n,
      F.coeff ij.1 * F⁻¹.coeff ij.2 = if n = 0 then 1 else 0 := by
  rw [← HahnSeries.coeff_mul, mul_inv_cancel₀ hF]
  simp

/-- The inverse of an actual periodic meromorphic cusp function is represented by the inverse of
its native convergent Laurent expansion.  This combines the existing native inverse identity with
the analytic Laurent convergence theorem; it is not a formal Hahn-series-only assertion. -/
theorem eventually_hasSum_nativeLaurentInverse
    {h : ℝ} {f : ℍ → ℂ} (hh : 0 < h) (hfper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum
        (fun n : ℤ ↦ (TauCeti.UpperHalfPlane.laurentQExpansion h f)⁻¹.coeff n *
          Periodic.qParam h τ ^ n)
        (f τ)⁻¹ := by
  have hsum := TauCeti.UpperHalfPlane.hasSum_laurentQExpansion hh (hfper.comp (·⁻¹))
    (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_inv hf)
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_inv hf] at hsum
  simpa using hsum

/-- Exact Laurent orders add under multiplication. -/
theorem orderTop_laurent_mul (F G : LaurentSeries ℂ) :
    (F * G).orderTop = F.orderTop + G.orderTop :=
  HahnSeries.orderTop_mul F G

/-- Successive scalar Laurent gauges compose by multiplying their series. -/
def ConvergentLaurentGauge.comp {h : ℝ} {f g : ℍ → ℂ}
    (F : ConvergentLaurentGauge h f) (G : ConvergentLaurentGauge h g) :
    LaurentSeries ℂ :=
  F.series * G.series

/-- The supplied convergent Laurent expansions genuinely multiply to the pointwise product.  The
sum is first stated on the full product lattice; regrouping its finite Hahn antidiagonals gives
the coefficient convolution in `comp_coeff`. -/
theorem ConvergentLaurentGauge.eventually_hasSum_product
    {h : ℝ} {f g : ℍ → ℂ} (F : ConvergentLaurentGauge h f)
    (G : ConvergentLaurentGauge h g) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum
        (fun ij : ℤ × ℤ ↦
          (F.series.coeff ij.1 * Periodic.qParam h τ ^ ij.1) *
            (G.series.coeff ij.2 * Periodic.qParam h τ ^ ij.2))
        (f τ * g τ) := by
  filter_upwards [F.eventually_hasSum, G.eventually_hasSum,
    F.eventually_summable_norm, G.eventually_summable_norm] with τ hF hG hFn hGn
  exact hF.mul hG
    (summable_mul_of_summable_norm' hFn hF.summable hGn hG.summable)

/-- Regroup an absolutely convergent bilateral product by the total Laurent degree.  This is the
analytic Cauchy-product step: the inner `tsum` is over the full addition fibre, not a merely
formal coefficient declaration. -/
private theorem hasSum_int_laurent_convolution
    {a b : ℤ → ℂ} {u A B : ℂ} (hu : u ≠ 0)
    (ha : HasSum (fun n ↦ a n * u ^ n) A)
    (hb : HasSum (fun n ↦ b n * u ^ n) B)
    (han : Summable fun n ↦ ‖a n * u ^ n‖)
    (hbn : Summable fun n ↦ ‖b n * u ^ n‖) :
    HasSum (fun n ↦ (∑' m, a m * b (n - m)) * u ^ n) (A * B) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.2, p.1 - p.2)
      invFun := fun p ↦ (p.1 + p.2, p.1)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  have hproduct :
      HasSum
        (fun p : ℤ × ℤ ↦ (a p.1 * u ^ p.1) * (b p.2 * u ^ p.2))
        (A * B) :=
    ha.mul hb (summable_mul_of_summable_norm' han ha.summable hbn hb.summable)
  have hreindexed := e.hasSum_iff.mpr hproduct
  have hgrouped :=
    hreindexed.prod_fiberwise fun n ↦ (hreindexed.summable.prod_factor n).hasSum
  convert hgrouped using 2 with n
  rw [← tsum_mul_right]
  congr 1 with m
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
  rw [show u ^ n = u ^ m * u ^ (n - m) by
    rw [← zpow_add₀ hu, add_sub_cancel]]
  ring

/-- The actual product is the sum of its single-index Laurent convolution.  This theorem consumes
the two analytic `HasSum` witnesses and their absolute convergence, then performs the degree-fibre
regrouping. -/
theorem ConvergentLaurentGauge.eventually_hasSum_convolution
    {h : ℝ} {f g : ℍ → ℂ} (F : ConvergentLaurentGauge h f)
    (G : ConvergentLaurentGauge h g) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum
        (fun n : ℤ ↦
          (∑' m : ℤ, F.series.coeff m * G.series.coeff (n - m)) *
            Periodic.qParam h τ ^ n)
        (f τ * g τ) := by
  filter_upwards [F.eventually_hasSum, G.eventually_hasSum,
    F.eventually_summable_norm, G.eventually_summable_norm] with τ hF hG hFn hGn
  exact hasSum_int_laurent_convolution (Periodic.qParam_ne_zero _) hF hG hFn hGn

/-- A supplied convergent inverse expansion gives the actual Laurent quotient, with coefficients
obtained by convolving the numerator with the native Hahn-series inverse. Both factors are
analytic `HasSum` witnesses; this is the cusp-level division used by scalar gauge transport. -/
theorem ConvergentLaurentGauge.eventually_hasSum_quotient
    {h : ℝ} {f g : ℍ → ℂ} (F : ConvergentLaurentGauge h f)
    (Finv : ConvergentLaurentGauge h f⁻¹) (hseries : Finv.series = F.series⁻¹)
    (G : ConvergentLaurentGauge h g) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum
        (fun n : ℤ ↦
          (∑' m : ℤ, G.series.coeff m * F.series⁻¹.coeff (n - m)) *
            Periodic.qParam h τ ^ n)
        (g τ * (f τ)⁻¹) := by
  simpa only [hseries, Pi.inv_apply] using G.eventually_hasSum_convolution Finv

@[simp]
theorem ConvergentLaurentGauge.comp_coeff {h : ℝ} {f g : ℍ → ℂ}
    (F : ConvergentLaurentGauge h f) (G : ConvergentLaurentGauge h g) (n : ℤ) :
    (F.comp G).coeff n =
      ∑ ij ∈ Finset.antidiagonal F.series.isPWO_support G.series.isPWO_support n,
        F.series.coeff ij.1 * G.series.coeff ij.2 :=
  laurentCoeff_mul F.series G.series n

/-- A Laurent series has a finite principal part bounded by `k`. -/
def HasPrincipalPartBound (F : LaurentSeries ℂ) (k : ℕ) : Prop :=
  ∀ n : ℤ, n < -k → F.coeff n = 0

/-- An order lower bound gives the corresponding finite principal-part bound. -/
theorem hasPrincipalPartBound_of_orderTop {F : LaurentSeries ℂ} {k : ℕ}
    (hF : ((-k : ℤ) : WithTop ℤ) ≤ F.orderTop) :
    HasPrincipalPartBound F k := by
  intro n hn
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  exact (WithTop.coe_lt_coe.mpr hn).trans_le hF

/-- Multiplying two finite principal parts gives the additive pole bound. -/
theorem hasPrincipalPartBound_mul_of_orderTop {F G : LaurentSeries ℂ} {k l : ℕ}
    (hF : ((-k : ℤ) : WithTop ℤ) ≤ F.orderTop)
    (hG : ((-l : ℤ) : WithTop ℤ) ≤ G.orderTop) :
    HasPrincipalPartBound (F * G) (k + l) := by
  apply hasPrincipalPartBound_of_orderTop
  rw [orderTop_laurent_mul]
  calc
    ((-(k + l : ℕ) : ℤ) : WithTop ℤ) =
        ((-k : ℤ) : WithTop ℤ) + ((-l : ℤ) : WithTop ℤ) := by
      norm_cast
      omega
    _ ≤ F.orderTop + G.orderTop := add_le_add hF hG

/-! ### Indicial translation and the complete ordinary local model -/

/-- Computing from the actual leading Laurent coefficients gives precisely
`I_new(X) = I_old(X-r)`. -/
theorem LaurentRegularSingularOperator.conjugateIndicialPolynomial_eq_shift
    (L : LaurentRegularSingularOperator) (r : ℤ) :
    L.conjugateIndicialPolynomial r = indicialShift L.indicialPolynomial r := by
  apply Polynomial.funext
  intro x
  rw [eval_indicialShift]
  simp only [LaurentRegularSingularOperator.conjugateIndicialPolynomial,
    LaurentRegularSingularOperator.indicialPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, eval_principalGaugeJetIndicial]

/-- Reading the indicial polynomial from the leading Laurent coefficients of the constructed
conjugate, rather than from an independently declared polynomial, gives the translated old
indicial polynomial. -/
theorem LaurentRegularSingularOperator.coefficientConjugateIndicialPolynomial_eq_shift
    (L : LaurentRegularSingularOperator) (r : ℤ) :
    L.coefficientConjugateIndicialPolynomial r = indicialShift L.indicialPolynomial r := by
  rw [L.coefficientConjugateIndicialPolynomial_eq, L.conjugateIndicialPolynomial_eq_shift]

/-- For an actual meromorphic local scalar of exact integral order, the coefficient-derived
conjugate indicial polynomial is the translated old indicial polynomial.  The exact order comes
from the genuine punctured factorization, not from a polynomial-equality hypothesis. -/
theorem HasExactMeromorphicOrder.conjugateIndicialPolynomial_eq_shift
    {g : ℂ → ℂ} {a : ℂ} {r : ℤ} (hg : HasExactMeromorphicOrder g a r)
    (L : LaurentRegularSingularOperator) :
    L.coefficientConjugateIndicialPolynomial r = indicialShift L.indicialPolynomial r := by
  obtain ⟨u, hu, hua, hfactor⟩ := hg.exists_eventuallyEq_zpow_mul
  exact L.coefficientConjugateIndicialPolynomial_eq_shift r

/-- Indicial polynomial of the ordinary monic equation `y^(s) = 0`. -/
def ordinaryIndicial (s : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range s, (Polynomial.X - Polynomial.C (i : ℂ))

/-- The indicial polynomial of the native ordinary model is the canonical descending
Pochhammer polynomial used for iterated derivatives. -/
theorem ordinaryIndicial_eq_descPochhammer (s : ℕ) :
    ordinaryIndicial s = descPochhammer ℂ s := by
  rw [TauCeti.descPochhammer_eq_prod_range]
  simp [ordinaryIndicial]

/-- An ordinary scalar equation with analytic coefficients and monic top derivative.  Unlike the
constant-coefficient model, the lower coefficients are arbitrary power series. -/
structure OrdinaryAnalyticMonicOperator where
  /-- Differential order. -/
  order : ℕ
  /-- Analytic coefficient series for every derivative order. -/
  coeff : ℕ → PowerSeries ℂ
  /-- The coefficient of the top derivative is one. -/
  coeff_top : coeff order = 1

/-- Regard an ordinary analytic monic equation as a regular-singular Laurent equation. -/
def OrdinaryAnalyticMonicOperator.toLaurentRegularSingularOperator
    (A : OrdinaryAnalyticMonicOperator) : LaurentRegularSingularOperator where
  order := A.order
  coeff i := A.coeff i
  coeff_top := by simpa using congrArg (fun F : PowerSeries ℂ ↦ (F : LaurentSeries ℂ)) A.coeff_top
  coeff_eq_zero_of_lt := by
    intro i hi n hn
    rw [PowerSeries.coeff_coe]
    rw [if_pos (by omega)]

/-- The negative Laurent degrees of the arbitrary lower analytic coefficients vanish, while the
monic top coefficient contributes one.  Hence every ordinary analytic monic equation has the
canonical ordinary indicial polynomial; this is derived rather than supplied as a hypothesis. -/
theorem OrdinaryAnalyticMonicOperator.indicialPolynomial_toLaurent
    (A : OrdinaryAnalyticMonicOperator) :
    A.toLaurentRegularSingularOperator.indicialPolynomial = ordinaryIndicial A.order := by
  unfold OrdinaryAnalyticMonicOperator.toLaurentRegularSingularOperator
  rw [ordinaryIndicial_eq_descPochhammer]
  simp only [LaurentRegularSingularOperator.indicialPolynomial]
  rw [Finset.sum_eq_single A.order]
  · simp [LaurentRegularSingularOperator.leadingCoeff,
      A.coeff_top]
  · intro i hi hne
    have hi' : i < A.order := by
      simp only [Finset.mem_range] at hi
      omega
    have hz : ({
        order := A.order
        coeff := fun i => (A.coeff i : LaurentSeries ℂ)
        coeff_top := by
          simpa using congrArg (fun F : PowerSeries ℂ ↦ (F : LaurentSeries ℂ)) A.coeff_top
        coeff_eq_zero_of_lt := by
          intro i hi n hn
          rw [PowerSeries.coeff_coe]
          rw [if_pos (by omega)]
      } : LaurentRegularSingularOperator).leadingCoeff i = 0 := by
      rw [LaurentRegularSingularOperator.leadingCoeff]
      change ((A.coeff i : LaurentSeries ℂ).coeff ((i : ℤ) - A.order)) = 0
      rw [PowerSeries.coeff_coe, if_pos (by omega)]
    rw [hz, Polynomial.C_0, zero_mul]
  · simp

/-- The full polynomial solution family of the ordinary equation `y^(s) = 0`, in its monomial
basis. -/
def ordinaryPolynomialSolution {s : ℕ} (c : Fin s → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin s, c j * z ^ (j : ℕ)

/-- The ordinary polynomial solution family is analytic at every point. -/
theorem analyticAt_ordinaryPolynomialSolution {s : ℕ} (c : Fin s → ℂ) (z : ℂ) :
    AnalyticAt ℂ (ordinaryPolynomialSolution c) z := by
  change AnalyticAt ℂ (fun w : ℂ ↦ ∑ j : Fin s, c j * w ^ (j : ℕ)) z
  fun_prop

/-- Every member of the complete `s`-parameter polynomial family solves `y^(s) = 0`. -/
theorem iteratedDeriv_ordinaryPolynomialSolution_eq_zero {s : ℕ} (c : Fin s → ℂ)
    (z : ℂ) :
    iteratedDeriv s (ordinaryPolynomialSolution c) z = 0 := by
  change iteratedDeriv s (fun w : ℂ ↦ ∑ j : Fin s, c j * w ^ (j : ℕ)) z = 0
  rw [iteratedDeriv_fun_sum]
  · apply Finset.sum_eq_zero
    intro j hj
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr j.isLt]
  · intro j hj
    fun_prop

/-- The native initial jet of the ordinary polynomial solution reads off its coefficient, with
the expected factorial normalization.  Thus the `s` coefficients are genuine independent
initial data, rather than merely a displayed family of solutions. -/
theorem iteratedDeriv_ordinaryPolynomialSolution_zero {s : ℕ} (c : Fin s → ℂ)
    (j : Fin s) :
    iteratedDeriv j (ordinaryPolynomialSolution c) 0 = ((j : ℕ).factorial : ℂ) * c j := by
  change iteratedDeriv j (fun w : ℂ ↦ ∑ i : Fin s, c i * w ^ (i : ℕ)) 0 = _
  rw [iteratedDeriv_fun_sum]
  · rw [Finset.sum_eq_single j]
    · rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
      simp [Nat.descFactorial_self]
      ring
    · intro i _ hij
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
      rcases lt_or_gt_of_ne hij with hij | hij
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hij]
      · have hne : (i : ℕ) - (j : ℕ) ≠ 0 :=
          ne_of_gt (Nat.sub_pos_of_lt hij)
        simp [hne]
    · simp
  · intro i _
    fun_prop

/-- Equality of all native initial jets determines the coefficient vector of an ordinary
order-`s` solution.  This is the injective half of the actual initial-jet parametrization. -/
theorem ordinaryPolynomialSolution_coeff_eq_of_initialJets_eq {s : ℕ}
    {c d : Fin s → ℂ}
    (hjet : ∀ j : Fin s,
      iteratedDeriv j (ordinaryPolynomialSolution c) 0 =
        iteratedDeriv j (ordinaryPolynomialSolution d) 0) :
    c = d := by
  funext j
  have hj := hjet j
  rw [iteratedDeriv_ordinaryPolynomialSolution_zero,
    iteratedDeriv_ordinaryPolynomialSolution_zero] at hj
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (j : ℕ)) hj

/-- Every prescribed order-`s` initial jet is realized by an explicit ordinary solution.  Along
with `ordinaryPolynomialSolution_coeff_eq_of_initialJets_eq`, this is the native finite-jet
existence and uniqueness statement for the ordinary model. -/
theorem exists_unique_ordinaryPolynomialSolution_initialJets {s : ℕ} (v : Fin s → ℂ) :
    ∃! c : Fin s → ℂ, ∀ j : Fin s,
      iteratedDeriv j (ordinaryPolynomialSolution c) 0 = v j := by
  let c : Fin s → ℂ := fun j ↦ ((j : ℕ).factorial : ℂ)⁻¹ * v j
  refine ⟨c, ?_, ?_⟩
  · intro j
    rw [iteratedDeriv_ordinaryPolynomialSolution_zero]
    simp [c, Nat.factorial_ne_zero]
  · intro d hd
    apply ordinaryPolynomialSolution_coeff_eq_of_initialJets_eq
    intro j
    rw [hd j]
    exact ((iteratedDeriv_ordinaryPolynomialSolution_zero c j).trans (by
      simp [c, Nat.factorial_ne_zero])).symm

/-- Gauging the complete ordinary polynomial family by `z^r` produces analytic solutions with
the exact divisibility jets forced by the zero of the scalar gauge. -/
theorem satisfiesDivisibilityJets_monomial_mul_ordinaryPolynomialSolution
    {s : ℕ} (r : ℕ) (c : Fin s → ℂ) :
    SatisfiesDivisibilityJets
      ((fun z : ℂ ↦ z ^ r) * ordinaryPolynomialSolution c) 0 r := by
  apply satisfiesDivisibilityJets_mul (monomial_hasExactAnalyticOrder r)
  exact analyticAt_ordinaryPolynomialSolution c 0

/-- Scalar conjugation translates all ordinary indicial factors. -/
theorem indicialShift_ordinaryIndicial (r : ℤ) (s : ℕ) :
    indicialShift (ordinaryIndicial s) r =
      ∏ i ∈ Finset.range s,
        (Polynomial.X - Polynomial.C ((r + (i : ℤ) : ℤ) : ℂ)) := by
  unfold ordinaryIndicial indicialShift
  rw [Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro i hi
  simp
  ring

/-- Every `r + j`, for `j < s`, is an indicial root after gauge by order `r`. -/
theorem eval_indicialShift_ordinaryIndicial_eq_zero
    (r : ℤ) {s j : ℕ} (hj : j < s) :
    (indicialShift (ordinaryIndicial s) r).eval ((r + (j : ℤ) : ℤ) : ℂ) = 0 := by
  rw [indicialShift_ordinaryIndicial]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  apply Finset.prod_eq_zero (i := j)
  · exact Finset.mem_range.mpr hj
  · norm_num

/-- Once the old ordinary equation has been identified from its actual Laurent leading
coefficients, every translated ordinary exponent is a root of the coefficient-derived conjugate
indicial polynomial.  The shift identity itself is proved by the Laurent coefficient calculation
above and is not an input here. -/
theorem LaurentRegularSingularOperator.eval_coefficientConjugateIndicialPolynomial_ordinary_eq_zero
    (L : LaurentRegularSingularOperator) {s j : ℕ}
    (hL : L.indicialPolynomial = ordinaryIndicial s) (r : ℤ) (hj : j < s) :
    (L.coefficientConjugateIndicialPolynomial r).eval
        ((r + (j : ℤ) : ℤ) : ℂ) = 0 := by
  rw [L.coefficientConjugateIndicialPolynomial_eq_shift, hL]
  exact eval_indicialShift_ordinaryIndicial_eq_zero r hj

/-- Every translated ordinary exponent is a root for an arbitrary analytic monic coefficient
family.  The old indicial polynomial is identified from its coefficients, not assumed. -/
theorem OrdinaryAnalyticMonicOperator.eval_conjugateIndicialPolynomial_eq_zero
    (A : OrdinaryAnalyticMonicOperator) {j : ℕ} (r : ℤ) (hj : j < A.order) :
    (A.toLaurentRegularSingularOperator.coefficientConjugateIndicialPolynomial r).eval
        ((r + (j : ℤ) : ℤ) : ℂ) = 0 := by
  exact LaurentRegularSingularOperator.eval_coefficientConjugateIndicialPolynomial_ordinary_eq_zero
    A.toLaurentRegularSingularOperator A.indicialPolynomial_toLaurent r hj

/-- An actual punctured scalar solution of the order-`s` ordinary equation after gauge by the
meromorphic monomial `z^r`.  The definition retains the ungauged analytic representative and the
real iterated-derivative equation; it is not a predicate about a predeclared polynomial. -/
def IsOrdinaryMeromorphicGaugeSolution (r : ℤ) (s : ℕ) (y : ℂ → ℂ) : Prop :=
  ∃ f : ℂ → ℂ,
    (∀ z, z ≠ 0 → y z = z ^ r * f z) ∧
      ∀ z, iteratedDeriv s f z = 0

/-- For every integral gauge order, including negative order, the actual monomial of exponent
`r+j` is a punctured solution whenever `j<s`. -/
theorem monomial_isOrdinaryMeromorphicGaugeSolution (r : ℤ) {s j : ℕ} (hj : j < s) :
    IsOrdinaryMeromorphicGaugeSolution r s (fun z : ℂ ↦ z ^ (r + (j : ℤ))) := by
  refine ⟨fun z : ℂ ↦ z ^ j, ?_, ?_⟩
  · intro z hz
    change z ^ (r + (j : ℤ)) = z ^ r * z ^ j
    rw [zpow_add₀ hz, zpow_natCast]
  · intro z
    rw [iteratedDeriv_pow]
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hj]

/-- The characteristic exponent attached to the actual punctured monomial solution is precisely
one of the roots of the translated ordinary indicial polynomial.  This connects the polynomial
calculation to real `z^r`/`z⁻¹` solutions rather than treating the shift definition alone as the
analytic conclusion. -/
theorem monomial_solution_and_indicial_root
    (L : LaurentRegularSingularOperator) {s j : ℕ}
    (hL : L.indicialPolynomial = ordinaryIndicial s) (r : ℤ) (hj : j < s) :
    IsOrdinaryMeromorphicGaugeSolution r s (fun z : ℂ ↦ z ^ (r + (j : ℤ))) ∧
      (L.coefficientConjugateIndicialPolynomial r).eval
        ((r + (j : ℤ) : ℤ) : ℂ) = 0 :=
  ⟨monomial_isOrdinaryMeromorphicGaugeSolution r hj,
    L.eval_coefficientConjugateIndicialPolynomial_ordinary_eq_zero hL r hj⟩

/-- Exact integral order of a nonzero Laurent gauge. -/
def HasExactLaurentOrder (F : LaurentSeries ℂ) (ν : ℤ) : Prop :=
  F.orderTop = ν

/-- A Laurent series of finite exact order is nonzero. -/
theorem HasExactLaurentOrder.ne_zero {F : LaurentSeries ℂ} {ν : ℤ}
    (hF : HasExactLaurentOrder F ν) : F ≠ 0 := by
  apply HahnSeries.orderTop_ne_top.mp
  rw [hF]
  exact WithTop.coe_ne_top

/-- Exact orders of composed gauges add. -/
theorem HasExactLaurentOrder.mul {F G : LaurentSeries ℂ} {ν μ : ℤ}
    (hF : HasExactLaurentOrder F ν) (hG : HasExactLaurentOrder G μ) :
    HasExactLaurentOrder (F * G) (ν + μ) := by
  rw [HasExactLaurentOrder, orderTop_laurent_mul, hF, hG]
  norm_cast

/-- The inverse of an exact-order Laurent gauge has the opposite exact order. -/
theorem HasExactLaurentOrder.inv {F : LaurentSeries ℂ} {ν : ℤ}
    (hF : HasExactLaurentOrder F ν) :
    HasExactLaurentOrder F⁻¹ (-ν) := by
  have hne := hF.ne_zero
  have heq : ((ν : ℤ) : WithTop ℤ) + F⁻¹.orderTop = 0 := by
    rw [← hF, ← orderTop_laurent_mul, mul_inv_cancel₀ hne, HahnSeries.orderTop_one]
  have hnot : F⁻¹.orderTop ≠ ⊤ := by
    intro htop
    rw [htop] at heq
    simp at heq
  obtain ⟨μ, hμ⟩ := WithTop.ne_top_iff_exists.mp hnot
  rw [HasExactLaurentOrder, ← hμ]
  rw [← hμ] at heq
  norm_cast at heq ⊢
  omega

/-- The actual Laurent coefficient multiplying derivative order `j` inside
`G · ∂ⁱ(G⁻¹ ·)`.  This retains the complete gauge series, including its analytic unit, rather
than replacing it by the monomial determined by its order. -/
def laurentGaugeJetCoeff (G : LaurentSeries ℂ) (i j : ℕ) : LaurentSeries ℂ :=
  if j ≤ i then
    (i.choose j : ℂ) •
      (G * (LaurentSeries.derivative ℂ)^[i - j] G⁻¹)
  else 0

private theorem orderTop_succ_le_of_le_of_coeff_eq_zero
    {F : LaurentSeries ℂ} {a : ℤ} (hF : (a : WithTop ℤ) ≤ F.orderTop)
    (ha : F.coeff a = 0) : ((a + 1 : ℤ) : WithTop ℤ) ≤ F.orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro n hn
  have hn' : n < a + 1 := by exact_mod_cast hn
  by_cases hna : n = a
  · simpa [hna] using ha
  · apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    exact (WithTop.coe_lt_coe.mpr (by omega)).trans_le hF

private theorem laurentCoeff_mul_at_lowerBounds
    {F H : LaurentSeries ℂ} {a b : ℤ}
    (hF : (a : WithTop ℤ) ≤ F.orderTop) (hH : (b : WithTop ℤ) ≤ H.orderTop) :
    (F * H).coeff (a + b) = F.coeff a * H.coeff b := by
  by_cases hFa : F.coeff a = 0
  · rw [hFa, zero_mul]
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    rw [HahnSeries.orderTop_mul]
    exact (show ((a + b : ℤ) : WithTop ℤ) <
        ((a + 1 : ℤ) : WithTop ℤ) + (b : WithTop ℤ) by
        norm_cast; omega).trans_le
      (add_le_add (orderTop_succ_le_of_le_of_coeff_eq_zero hF hFa) hH)
  · by_cases hHb : H.coeff b = 0
    · rw [hHb, mul_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      rw [HahnSeries.orderTop_mul]
      exact (show ((a + b : ℤ) : WithTop ℤ) <
          (a : WithTop ℤ) + ((b + 1 : ℤ) : WithTop ℤ) by
          norm_cast; omega).trans_le
        (add_le_add hF (orderTop_succ_le_of_le_of_coeff_eq_zero hH hHb))
    · have hFexact : F.orderTop = a :=
        le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hFa) hF
      have hHexact : H.orderTop = b :=
        le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hHb) hH
      have hFHne : F * H ≠ 0 :=
        mul_ne_zero (HahnSeries.ne_zero_of_coeff_ne_zero hFa)
          (HahnSeries.ne_zero_of_coeff_ne_zero hHb)
      calc
        (F * H).coeff (a + b) = (F * H).leadingCoeff := by
          rw [HahnSeries.leadingCoeff_of_ne_zero hFHne]
          congr 1
          exact ((WithTop.untop_eq_iff _).mpr (by
            rw [HahnSeries.orderTop_mul, hFexact, hHexact]
            norm_cast)).symm
        _ = F.leadingCoeff * H.leadingCoeff := HahnSeries.leadingCoeff_mul F H
        _ = F.coeff a * H.coeff b := by
          rw [HahnSeries.leadingCoeff_of_ne_zero
              (HahnSeries.ne_zero_of_coeff_ne_zero hFa),
            HahnSeries.leadingCoeff_of_ne_zero
              (HahnSeries.ne_zero_of_coeff_ne_zero hHb)]
          congr 2
          · exact (WithTop.untop_eq_iff _).mpr hFexact
          · exact (WithTop.untop_eq_iff _).mpr hHexact

private theorem iteratedDerivative_inv_orderTop
    {G : LaurentSeries ℂ} {ν : ℤ} (hν : HasExactLaurentOrder G ν)
    (k : ℕ) :
    (((-ν - k : ℤ)) : WithTop ℤ) ≤
      ((LaurentSeries.derivative ℂ)^[k] G⁻¹).orderTop := by
  have hinv := hν.inv
  rw [HahnSeries.le_orderTop_iff_forall]
  intro n hn
  rw [LaurentSeries.derivative_iterate_coeff]
  apply smul_eq_zero_of_right
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  rw [hinv]
  have hn' : n < -ν - k := by exact_mod_cast hn
  exact_mod_cast (show n + k < -ν by omega)

private theorem iteratedDerivative_inv_coeff
    (G : LaurentSeries ℂ) (ν : ℤ) (k : ℕ) :
    ((LaurentSeries.derivative ℂ)^[k] G⁻¹).coeff (-ν - k) =
      (descPochhammer ℂ k).eval (-(ν : ℂ)) * G⁻¹.coeff (-ν) := by
  rw [LaurentSeries.derivative_iterate_coeff]
  simp only [sub_add_cancel]
  rw [← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
  congr 1
  rw [← Polynomial.eval_eq_smeval]
  rw [← descPochhammer_map (Int.castRingHom ℂ)]
  simp

/-- The analytic unit in an exact-order Laurent gauge makes no contribution at the leading
degree of a conjugated jet.  The proof uses the actual inverse, iterated derivative, and Hahn
product; only their lowest possible coefficients can contribute. -/
theorem laurentGaugeJetCoeff_leadingCoeff
    {G : LaurentSeries ℂ} {ν : ℤ} (hν : HasExactLaurentOrder G ν)
    (i j : ℕ) :
    (laurentGaugeJetCoeff G i j).coeff ((j : ℤ) - i) =
      (principalGaugeJetLaurentCoeff ν i j).coeff ((j : ℤ) - i) := by
  have hne := hν.ne_zero
  by_cases hji : j ≤ i
  · let k := i - j
    let H := (LaurentSeries.derivative ℂ)^[k] G⁻¹
    have hinv := hν.inv
    have hGlead : G.leadingCoeff = G.coeff ν := by
      rw [HahnSeries.leadingCoeff_of_ne_zero hne]
      congr 1
      exact (WithTop.untop_eq_iff _).mpr hν
    have hinvne : G⁻¹ ≠ 0 := inv_ne_zero hne
    have hIlead : G⁻¹.leadingCoeff = G⁻¹.coeff (-ν) := by
      rw [HahnSeries.leadingCoeff_of_ne_zero hinvne]
      congr 1
      exact (WithTop.untop_eq_iff _).mpr hinv
    have hunit : G.coeff ν * G⁻¹.coeff (-ν) = 1 := by
      rw [← hGlead, ← hIlead, ← HahnSeries.leadingCoeff_mul,
        mul_inv_cancel₀ hne]
      simp
    have hHbelow : ((-ν - k : ℤ) : WithTop ℤ) ≤ H.orderTop :=
      iteratedDerivative_inv_orderTop hν k
    have hHcoeff : H.coeff (-ν - k) =
        (descPochhammer ℂ k).eval (-(ν : ℂ)) * G⁻¹.coeff (-ν) :=
      iteratedDerivative_inv_coeff G ν k
    have hprod : (G * H).coeff (-k) = (descPochhammer ℂ k).eval (-(ν : ℂ)) := by
      calc
        (G * H).coeff (-k) = G.coeff ν * H.coeff (-ν - k) := by
          have hGlow : ((ν : ℤ) : WithTop ℤ) ≤ G.orderTop := by rw [hν]
          have h := laurentCoeff_mul_at_lowerBounds hGlow hHbelow
          have hsum : ν + (-ν - (k : ℤ)) = -(k : ℤ) := by ring
          rw [hsum] at h
          exact h
        _ = G.coeff ν *
            ((descPochhammer ℂ k).eval (-(ν : ℂ)) * G⁻¹.coeff (-ν)) := by
          rw [hHcoeff]
        _ = (descPochhammer ℂ k).eval (-(ν : ℂ)) := by
          calc
            G.coeff ν *
                ((descPochhammer ℂ k).eval (-(ν : ℂ)) * G⁻¹.coeff (-ν)) =
                (descPochhammer ℂ k).eval (-(ν : ℂ)) *
                  (G.coeff ν * G⁻¹.coeff (-ν)) := by ring
            _ = (descPochhammer ℂ k).eval (-(ν : ℂ)) := by rw [hunit, mul_one]
    rw [laurentGaugeJetCoeff, if_pos hji, principalGaugeJetLaurentCoeff_coeff]
    have htarget : (j : ℤ) - i = -(k : ℤ) := by simp [k]; omega
    rw [htarget, HahnSeries.coeff_smul]
    simpa [H, k, smul_eq_mul] using
      congrArg (fun z : ℂ ↦ (i.choose j : ℂ) * z) hprod
  · have hij : i < j := Nat.lt_of_not_ge hji
    simp [laurentGaugeJetCoeff, hji, principalGaugeJetLaurentCoeff,
      Nat.choose_eq_zero_of_lt hij]

/-- Every coefficient below the formal jet degree vanishes for the complete Laurent gauge,
including when cancellation raises its true order. -/
theorem laurentGaugeJetCoeff_orderTop
    {G : LaurentSeries ℂ} {ν : ℤ} (hν : HasExactLaurentOrder G ν)
    (i j : ℕ) :
    (((j : ℤ) - i : ℤ) : WithTop ℤ) ≤ (laurentGaugeJetCoeff G i j).orderTop := by
  by_cases hji : j ≤ i
  · let k := i - j
    have hderiv := iteratedDerivative_inv_orderTop hν k
    rw [laurentGaugeJetCoeff, if_pos hji, HahnSeries.le_orderTop_iff_forall]
    intro n hn
    rw [HahnSeries.coeff_smul]
    apply smul_eq_zero_of_right
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    rw [HahnSeries.orderTop_mul, hν]
    have hsum := add_le_add_left hderiv ((ν : ℤ) : WithTop ℤ)
    have hn' : n < (j : ℤ) - i := by exact_mod_cast hn
    have htarget : (j : ℤ) - i = -k := by simp [k]; omega
    have hlt : (n : WithTop ℤ) <
        ((ν : ℤ) : WithTop ℤ) + (((-ν - k : ℤ)) : WithTop ℤ) := by
      norm_cast
      rw [htarget] at hn'
      omega
    exact hlt.trans_le (by simpa [k, add_comm] using hsum)
  · simp [laurentGaugeJetCoeff, hji]

/-- The full coefficient of derivative order `j` after conjugating by the complete Laurent
series `G`, including its nonconstant unit. -/
def LaurentRegularSingularOperator.seriesConjugateCoeff
    (L : LaurentRegularSingularOperator) (G : LaurentSeries ℂ) (j : ℕ) : LaurentSeries ℂ :=
  ∑ i ∈ Finset.range (L.order + 1), L.coeff i * laurentGaugeJetCoeff G i j

/-- At the regular-singular degree, actual convolution sees only the leading old coefficient
and the leading gauge jet; all coefficients of the nonconstant unit cancel from this term. -/
theorem LaurentRegularSingularOperator.seriesConjugateCoeff_leadingCoeff
    (L : LaurentRegularSingularOperator) {G : LaurentSeries ℂ} {ν : ℤ}
    (hν : HasExactLaurentOrder G ν) (j : ℕ) :
    (L.seriesConjugateCoeff G j).coeff ((j : ℤ) - L.order) =
      ∑ i ∈ Finset.range (L.order + 1),
        L.leadingCoeff i * (laurentGaugeJetCoeff G i j).coeff ((j : ℤ) - i) := by
  rw [LaurentRegularSingularOperator.seriesConjugateCoeff, HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ L.order := by
    simp only [Finset.mem_range] at hi
    omega
  have hdegree : (j : ℤ) - L.order =
      ((i : ℤ) - L.order) + ((j : ℤ) - i) := by omega
  rw [hdegree, laurentCoeff_mul_at_lowerBounds]
  · rw [LaurentRegularSingularOperator.leadingCoeff]
  · rw [HahnSeries.le_orderTop_iff_forall]
    intro n hn
    exact L.coeff_eq_zero_of_lt i hi' n (by exact_mod_cast hn)
  · exact laurentGaugeJetCoeff_orderTop hν i j

/-- The indicial polynomial read from the genuinely conjugated Laurent coefficient series. -/
def LaurentRegularSingularOperator.seriesConjugateIndicialPolynomial
    (L : LaurentRegularSingularOperator) (G : LaurentSeries ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (L.order + 1),
    Polynomial.C ((L.seriesConjugateCoeff G j).coeff ((j : ℤ) - L.order)) *
      descPochhammer ℂ j

/-- A complete Laurent gauge has the same indicial polynomial as its principal monomial. -/
theorem LaurentRegularSingularOperator.seriesConjugateIndicialPolynomial_eq
    (L : LaurentRegularSingularOperator) {G : LaurentSeries ℂ} {ν : ℤ}
    (hν : HasExactLaurentOrder G ν) :
    L.seriesConjugateIndicialPolynomial G = L.coefficientConjugateIndicialPolynomial ν := by
  rw [LaurentRegularSingularOperator.seriesConjugateIndicialPolynomial,
    LaurentRegularSingularOperator.coefficientConjugateIndicialPolynomial]
  apply Finset.sum_congr rfl
  intro j _
  rw [L.seriesConjugateCoeff_leadingCoeff hν]
  congr 2
  rw [L.conjugateCoeff_leadingCoeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [laurentGaugeJetCoeff_leadingCoeff hν]

/-- For an ordinary analytic monic equation, the complete Laurent gauge has the translated
ordinary roots.  No indicial-polynomial equality is supplied by the caller: it follows from the
analytic lower coefficients and the monic top coefficient. -/
theorem OrdinaryAnalyticMonicOperator.eval_seriesConjugateIndicialPolynomial_eq_zero
    (A : OrdinaryAnalyticMonicOperator) {G : LaurentSeries ℂ} {ν : ℤ}
    (hν : HasExactLaurentOrder G ν) {j : ℕ} (hj : j < A.order) :
    (A.toLaurentRegularSingularOperator.seriesConjugateIndicialPolynomial G).eval
        ((ν + (j : ℤ) : ℤ) : ℂ) = 0 := by
  rw [A.toLaurentRegularSingularOperator.seriesConjugateIndicialPolynomial_eq hν]
  exact
    A.toLaurentRegularSingularOperator.eval_coefficientConjugateIndicialPolynomial_ordinary_eq_zero
      A.indicialPolynomial_toLaurent ν hj

/-- A nonzero gauge of exact order gives the inverse pole bound, including negative order. -/
theorem hasPrincipalPartBound_inv {F : LaurentSeries ℂ} {ν : ℤ} {k : ℕ}
    (hF : HasExactLaurentOrder F ν) (hk : -(k : ℤ) ≤ -ν) :
    HasPrincipalPartBound F⁻¹ k := by
  apply hasPrincipalPartBound_of_orderTop
  rw [hF.inv]
  exact WithTop.coe_le_coe.mpr hk

/-- The indicial polynomial at a cusp is read from the leading Laurent coefficients obtained after
conjugation by the exact order of the supplied convergent fixed-width gauge. -/
def ConvergentLaurentGauge.cuspIndicialPolynomial
    {h : ℝ} {g : ℍ → ℂ} (G : ConvergentLaurentGauge h g)
    (L : LaurentRegularSingularOperator) :
    Polynomial ℂ :=
  L.seriesConjugateIndicialPolynomial G.series

/-- Actual fixed-width Laurent conjugation translates the old coefficient-derived indicial
polynomial by the exact cusp order.  This invokes the local leading-coefficient calculation;
it is not the definitional unfolding of `indicialShift`. -/
theorem ConvergentLaurentGauge.cuspIndicialPolynomial_eq_shift
    {h : ℝ} {g : ℍ → ℂ} (G : ConvergentLaurentGauge h g) {ν : ℤ}
    (hν : HasExactLaurentOrder G.series ν) (L : LaurentRegularSingularOperator) :
    G.cuspIndicialPolynomial L = indicialShift L.indicialPolynomial ν := by
  rw [ConvergentLaurentGauge.cuspIndicialPolynomial,
    L.seriesConjugateIndicialPolynomial_eq hν,
    L.coefficientConjugateIndicialPolynomial_eq_shift]

end

end MeromorphicScalarGauge
end ModularForm
