/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.Analysis.Meromorphic.PrincipalPart
import TauCeti.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.LinearAlgebra.LinearIndependent.Restrict
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.IteratedDeriv
import TauCeti.Analysis.Analytic.IteratedFDeriv
public import TauCeti.Analysis.Calculus.DSlope.Basic

/-!
# Taylor series of functions of one variable

The Taylor series `TauCeti.taylorSeries f a` of a function `f : 𝕜 → A` at `a`, with values in a
normed algebra `A`, is the formal power series whose `n`-th coefficient is the value at `a` of the
`n`-th iterated divided difference `(swap dslope a)^[n] f`. It uses no choice of a power series of
`f`, and it depends only on the germ of `f` at `a` (`TauCeti.taylorSeries_congr`). When `f` has a
power series `p` at `a`, its coefficients are the coefficients `p.coeff n`
(`HasFPowerSeriesAt.coeff_taylorSeries`). Mathlib's `ftaylorSeries` records the iterated derivatives
of a function as a formal multilinear series at each point; `TauCeti.taylorSeries` is the
one-variable expansion as an element of the ring `PowerSeries A`, where formal expansions can be
multiplied.

For functions analytic at `a`, the Taylor series is additive and multiplicative, it determines the
germ of the function, and it turns composition into formal substitution (`PowerSeries.subst`).
Multiplicativity rests on the product rule for divided differences, `TauCeti.dslope_mul`, which
gives the Cauchy product formula for the coefficients of the power series of a product
(`HasFPowerSeriesAt.coeff_mul`). This is the coefficient calculus with which formal expansions of
germs of analytic and meromorphic functions are compared with the functions themselves.

## Main declarations

* `HasFPowerSeriesAt.coeff_mul`: the coefficients of the power series of `f * g` are the Cauchy
  products of those of `f` and `g`.
* `TauCeti.taylorSeries`: the Taylor series at a point, as a formal power series.
* `TauCeti.taylorCoeff`: the matrix of entrywise Taylor coefficients at an arbitrary point.
* `TauCeti.taylorMatrix`: the entrywise Taylor series of a matrix-valued function at any point.
* `TauCeti.taylorSeries_mulVec`: the Taylor series of a matrix-vector product.
* `AnalyticAt.X_pow_dvd_taylorSeries_iff`: divisibility by a power of `X` detects analytic order.
* `TauCeti.taylorSeries_add`, `TauCeti.taylorSeries_mul`, `TauCeti.taylorSeries_const`,
  `TauCeti.taylorSeries_const_smul`, `TauCeti.taylorSeries_pow`, `TauCeti.taylorSeries_prod`,
  `AnalyticAt.taylorSeries_eval`: on analytic functions, `TauCeti.taylorSeries` preserves
  constants, sums, products, scalar multiples, powers, and polynomial evaluation.
* `TauCeti.taylorSeries_const_add_const_mul_zero`, `TauCeti.taylorSeries_aeval_zero`: the Taylor
  series at `0` of an affine function and of a polynomial function.
* `TauCeti.taylorSeries_eq_C_add_X_mul`: the constant term and divided-difference tail.
* `TauCeti.taylorSeries_inj`, `AnalyticOnNhd.eq_of_taylorSeries_eq`: two functions analytic at `a`
  have the same Taylor series at `a` exactly when they agree near `a`, and globally analytic
  functions on a preconnected normed field with the same Taylor series at `a` are equal everywhere.
* `AnalyticAt.eventually_hasSum_taylorSeries`: near `a`, an analytic function is the sum of its
  Taylor series at `a`.
* `AnalyticAt.factorial_smul_coeff_taylorSeries`,
  `AnalyticAt.coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv`,
  `AnalyticAt.coeff_taylorSeries_eq_iteratedDeriv_div`,
  `AnalyticAt.curry_left_coeff_taylorSeries_snd`: `n! • aₙ` is the `n`-th iterated
  derivative, in characteristic zero `aₙ = (n!)⁻¹ • iteratedDeriv n f a` (or
  `iteratedDeriv n f a / n!` into a normed field), and in characteristic zero slice Taylor
  coefficients of a jointly analytic family are analytic in the parameter.
* `TauCeti.derivative_taylorSeries`: formal differentiation of `taylorSeries f a` gives
  `taylorSeries (deriv f) a`.
* `TauCeti.taylorSeries_comp`, `TauCeti.taylorSeries_comp_mul_left`,
  `TauCeti.taylorSeries_comp_mul_left_zero`: the Taylor series of a
  composition `F ∘ φ` of scalar analytic functions is the formal substitution of the Taylor series
  of `φ - φ a` into that of `F`, specializing to `PowerSeries.rescale` for left multiplication.

## Provenance

The Taylor-algebra, divided-coefficient, formal-derivative, and left-rescaling lemmas
(`TauCeti.taylorSeries_prod`, `AnalyticAt.coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv`,
`AnalyticAt.coeff_taylorSeries_eq_iteratedDeriv_div`, `AnalyticAt.taylorSeries_eval`,
`TauCeti.derivative_taylorSeries`, `TauCeti.taylorSeries_comp_mul_left`) are adapted from
`grh/src/Lib/CM/Sigma/Basic.lean` (`New.taylorAtZero`) and
`grh/src/Lib/General/Analysis/MeanValueAndTaylor.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), refactored onto
`TauCeti.taylorSeries` over arbitrary `[NontriviallyNormedField 𝕜]` and centers `a : 𝕜`.

## References

* Lars V. Ahlfors, *Complex Analysis*, 3rd edition, McGraw-Hill, 1979, Chapter 5, §1.2.
-/

public noncomputable section

open Filter Finset Function Topology

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  {f g : 𝕜 → A} {a : 𝕜}

namespace FormalMultilinearSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The coefficients of a sum of formal multilinear series in one variable are the sums of their
coefficients. -/
@[simp]
theorem coeff_add (p q : FormalMultilinearSeries 𝕜 𝕜 E) (n : ℕ) :
    (p + q).coeff n = p.coeff n + q.coeff n :=
  (rfl)

/-- The coefficients of a scalar multiple of a formal multilinear series in one variable are the
scalar multiples of its coefficients. -/
@[simp]
theorem coeff_smul {R : Type*} [Semiring R] [Module R E] [ContinuousConstSMul R E]
    [SMulCommClass 𝕜 R E] (c : R) (p : FormalMultilinearSeries 𝕜 𝕜 E) (n : ℕ) :
    (c • p).coeff n = c • p.coeff n :=
  (rfl)

end FormalMultilinearSeries

/-- **The Cauchy product formula for power series coefficients.** If `f`, `g` and `f * g` have
the power series `p`, `q` and `r` at `a`, then the `n`-th coefficient of `r` is
`∑_{i + j = n} p.coeff i * q.coeff j`. -/
theorem HasFPowerSeriesAt.coeff_mul {p q r : FormalMultilinearSeries 𝕜 𝕜 A}
    (hf : HasFPowerSeriesAt f p a) (hg : HasFPowerSeriesAt g q a)
    (hfg : HasFPowerSeriesAt (f * g) r a) (n : ℕ) :
    r.coeff n = ∑ x ∈ antidiagonal n, p.coeff x.1 * q.coeff x.2 := by
  induction n generalizing f p r with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, sum_singleton, FormalMultilinearSeries.coeff, hfg.coeff_zero,
      FormalMultilinearSeries.coeff, hf.coeff_zero, FormalMultilinearSeries.coeff, hg.coeff_zero,
      Pi.mul_apply]
  | succ n ih =>
    -- The divided difference of `f * g` is `f a • dslope g a + dslope f a * g`, whose power
    -- series is `f a • q.fslope + r'` for a power series `r'` of `dslope f a * g`.
    obtain ⟨r', hr'⟩ := (hf.analyticAt.dslope a).mul hg.analyticAt
    have hd : dslope (f * g) a = f a • dslope g a + dslope f a * g :=
      funext (TauCeti.dslope_mul hf.differentiableAt hg.differentiableAt)
    have hfg' : HasFPowerSeriesAt (dslope (f * g) a) (f a • q.fslope + r') a := by
      rw [hd]
      exact hg.dslope_fslope.const_smul.add hr'
    have hcoeff := congrArg (FormalMultilinearSeries.coeff · n)
      (hfg.dslope_fslope.eq_formalMultilinearSeries hfg')
    have ih' := ih hf.dslope_fslope hr'
    have hp0 : p.coeff 0 = f a := by rw [FormalMultilinearSeries.coeff, hf.coeff_zero]
    simp only [FormalMultilinearSeries.coeff_fslope] at hcoeff ih'
    rw [hcoeff, Finset.Nat.sum_antidiagonal_succ, ← ih', ← q.coeff_fslope,
      FormalMultilinearSeries.coeff_add, FormalMultilinearSeries.coeff_smul, smul_eq_mul, hp0]

namespace TauCeti

variable (f a) in
/-- The **Taylor series** of `f` at `a`: the formal power series whose `n`-th coefficient is the
value at `a` of the `n`-th iterated divided difference `(swap dslope a)^[n] f`. If `f` has a power
series `p` at `a`, these are the coefficients of `p` (`HasFPowerSeriesAt.coeff_taylorSeries`). -/
def taylorSeries : PowerSeries A :=
  PowerSeries.mk fun n ↦ (swap dslope a)^[n] f a

variable (f a) in
/-- The `n`-th coefficient of the Taylor series of `f` at `a` is the value at `a` of the `n`-th
iterated divided difference. -/
@[simp]
theorem coeff_taylorSeries (n : ℕ) :
    PowerSeries.coeff n (taylorSeries f a) = (swap dslope a)^[n] f a :=
  PowerSeries.coeff_mk _ _

/-- An analytic function vanishes to order at least `k` exactly when its Taylor series
is divisible by `X ^ k`. -/
theorem _root_.AnalyticAt.X_pow_dvd_taylorSeries_iff (hf : AnalyticAt 𝕜 f a) {k : ℕ} :
    PowerSeries.X ^ k ∣ taylorSeries f a ↔ k ≤ analyticOrderAt f a := by
  simp only [PowerSeries.X_pow_dvd_iff, coeff_taylorSeries]
  refine ⟨fun h ↦ (natCast_le_analyticOrderAt hf).mpr
    ⟨_, hf.iterate_dslope a k, Filter.Eventually.of_forall fun z ↦ ?_⟩,
    fun h _ hi ↦ iterate_dslope_apply_eq_zero_of_lt h hi⟩
  exact (pow_sub_smul_iterate_dslope_of_zero k h z).symm

/-- The coefficients of the Taylor series of `f` at `a` are those of any power series of `f`
at `a`. -/
theorem _root_.HasFPowerSeriesAt.coeff_taylorSeries {p : FormalMultilinearSeries 𝕜 𝕜 A}
    (hp : HasFPowerSeriesAt f p a) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries f a) = p.coeff n := by
  rw [TauCeti.coeff_taylorSeries, hp.iterate_dslope_apply_eq_coeff]

/-- The Taylor series of `f` at `a` depends only on the germ of `f` at `a`. -/
theorem taylorSeries_congr (h : f =ᶠ[𝓝 a] g) : taylorSeries f a = taylorSeries g a := by
  have key : ∀ n, (swap dslope a)^[n] f =ᶠ[𝓝 a] (swap dslope a)^[n] g := fun n ↦ by
    induction n with
    | zero => exact h
    | succ n ih =>
      simp only [iterate_succ_apply']
      exact ih.dslope
  ext n
  rw [coeff_taylorSeries, coeff_taylorSeries, (key n).eq_of_nhds]

/-- The Taylor series of a constant function is constant. -/
@[simp]
theorem taylorSeries_const (c : A) : taylorSeries (fun _ : 𝕜 ↦ c) a = PowerSeries.C c := by
  ext n
  rw [hasFPowerSeriesAt_const.coeff_taylorSeries, PowerSeries.coeff_C]
  rcases n with _ | n
  · simp only [↓reduceIte]
    exact (hasFPowerSeriesAt_const (𝕜 := 𝕜) (e := a) (c := c)).coeff_zero 1
  · simp only [Nat.succ_ne_zero, ↓reduceIte, FormalMultilinearSeries.coeff,
      constFormalMultilinearSeries_apply_succ, zero_apply]

/-- The Taylor series of a sum of functions analytic at `a` is the sum of their Taylor series. -/
@[simp]
theorem taylorSeries_add (hf : AnalyticAt 𝕜 f a) (hg : AnalyticAt 𝕜 g a) :
    taylorSeries (f + g) a = taylorSeries f a + taylorSeries g a := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  ext n
  rw [map_add, (hp.add hq).coeff_taylorSeries, hp.coeff_taylorSeries, hq.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_add]

/-- **Taylor series of a product.** The Taylor series of a product of functions analytic at `a`
is the product of their Taylor series. -/
@[simp]
theorem taylorSeries_mul (hf : AnalyticAt 𝕜 f a) (hg : AnalyticAt 𝕜 g a) :
    taylorSeries (f * g) a = taylorSeries f a * taylorSeries g a := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  obtain ⟨r, hr⟩ := (hp.analyticAt.mul hq.analyticAt : AnalyticAt 𝕜 (f * g) a)
  ext n
  rw [hr.coeff_taylorSeries, hp.coeff_mul hq hr, PowerSeries.coeff_mul]
  simp only [hp.coeff_taylorSeries, hq.coeff_taylorSeries]

/-- The Taylor series of `c • f`, for `c : A` and `f` analytic at `a`, is the constant series `c`
times the Taylor series of `f`. -/
@[simp]
theorem taylorSeries_const_smul (c : A) (hf : AnalyticAt 𝕜 f a) :
    taylorSeries (c • f) a = PowerSeries.C c * taylorSeries f a := by
  rw [show c • f = (fun _ ↦ c) * f from funext fun _ ↦ smul_eq_mul .., taylorSeries_mul
    analyticAt_const hf, taylorSeries_const]

/-- The Taylor series of a power of a function analytic at `a` is the power of its Taylor
series. -/
@[simp]
theorem taylorSeries_pow (hf : AnalyticAt 𝕜 f a) (n : ℕ) :
    taylorSeries (f ^ n) a = taylorSeries f a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Pi.one_def, taylorSeries_const, map_one]
  | succ n ih => rw [pow_succ, taylorSeries_mul (hf.pow n) hf, ih, pow_succ]

/-- The Taylor series at `a` of the coordinate `z ↦ z - a` is the variable `X`. -/
@[simp]
theorem taylorSeries_sub_const : taylorSeries (fun z : 𝕜 ↦ z - a) a = PowerSeries.X := by
  have hd : dslope (fun z : 𝕜 ↦ z - a) a = fun _ ↦ 1 := funext fun b ↦ by
    rcases eq_or_ne b a with rfl | hb
    · rw [dslope_same, deriv_sub_const, deriv_id'']
    · rw [dslope_of_ne _ hb, slope_def_field, sub_self, sub_zero, div_self (sub_ne_zero.2 hb)]
  ext n
  rcases n with _ | n
  · simp
  · -- `swap dslope a f` is `dslope f a` by the definition of `Function.swap`.
    rw [coeff_taylorSeries, iterate_succ_apply, show swap dslope a (fun z : 𝕜 ↦ z - a) = _ from hd,
      ← coeff_taylorSeries, taylorSeries_const, PowerSeries.coeff_C, PowerSeries.coeff_X]
    rcases n with _ | n <;> simp

/-- The Taylor series of the identity function at zero is the variable `X`. -/
@[simp]
theorem taylorSeries_id : taylorSeries (fun z : 𝕜 ↦ z) 0 = PowerSeries.X := by
  simpa using (taylorSeries_sub_const (𝕜 := 𝕜) (a := 0))

/-- The Taylor series of the monomial `z ↦ z ^ n` at zero is `X ^ n`. -/
@[simp]
theorem taylorSeries_pow_id (n : ℕ) :
    taylorSeries (fun z : 𝕜 ↦ z ^ n) 0 = PowerSeries.X ^ n := by
  have h := taylorSeries_pow (analyticAt_id (𝕜 := 𝕜) (z := 0)) n
  rw [Function.id_def, taylorSeries_id] at h
  simpa [Pi.pow_def] using h

/-- The Taylor series is its constant term plus `X` times the Taylor series of the
divided difference at the same centre. -/
theorem taylorSeries_eq_C_add_X_mul :
    taylorSeries f a = PowerSeries.C (f a) +
      PowerSeries.X * taylorSeries (dslope f a) a := by
  ext (_ | n)
  · simp
  · simp only [map_add, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte,
      PowerSeries.coeff_succ_X_mul, zero_add, coeff_taylorSeries, iterate_succ_apply]

/-- The constant coefficient of the Taylor series of `f` at `a` is `f a`. -/
@[simp]
theorem constantCoeff_taylorSeries : PowerSeries.constantCoeff (taylorSeries f a) = f a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries, iterate_zero_apply]

/-- The Taylor series of the pointwise inverse of an analytic function is the inverse of its
Taylor series when the function is nonzero at the centre. -/
@[simp]
theorem taylorSeries_inv {L : Type*} [NormedField L] [NormedAlgebra 𝕜 L] {f : 𝕜 → L}
    (hf : AnalyticAt 𝕜 f a) (ha : f a ≠ 0) :
    taylorSeries f⁻¹ a = (taylorSeries f a)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simpa using ha)).mpr
  rw [← taylorSeries_mul (hf.inv ha) hf,
    ← map_one (PowerSeries.C : L →+* PowerSeries L), ← taylorSeries_const (a := a) (1 : L)]
  apply taylorSeries_congr
  filter_upwards [hf.continuousAt.eventually_ne ha] with z hz
  exact inv_mul_cancel₀ hz

/-- The Taylor series of the zero function is zero. -/
@[simp]
theorem taylorSeries_zero : taylorSeries (0 : 𝕜 → A) a = 0 := by
  rw [Pi.zero_def, taylorSeries_const, map_zero]

/-- The Taylor series of the negative of a function is the negative of its Taylor series. -/
@[simp]
theorem taylorSeries_neg : taylorSeries (-f) a = -taylorSeries f a := by
  have key : ∀ n, (swap dslope a)^[n] (-f) = -(swap dslope a)^[n] f := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      -- `swap dslope a f` is `dslope f a` by the definition of `Function.swap`.
      exact dslope_neg _ a
  ext n
  rw [coeff_taylorSeries, map_neg, coeff_taylorSeries, key, Pi.neg_apply]

/-- The Taylor series of a difference of functions analytic at `a` is the difference of their
Taylor series. -/
@[simp]
theorem taylorSeries_sub (hf : AnalyticAt 𝕜 f a) (hg : AnalyticAt 𝕜 g a) :
    taylorSeries (f - g) a = taylorSeries f a - taylorSeries g a := by
  rw [sub_eq_add_neg, taylorSeries_add hf hg.neg, taylorSeries_neg, sub_eq_add_neg]

/-- The Taylor series of a finite sum of functions analytic at `a` is the sum of their Taylor
series. -/
theorem taylorSeries_sum {ι : Type*} (s : Finset ι) {f : ι → 𝕜 → A}
    (hf : ∀ i ∈ s, AnalyticAt 𝕜 (f i) a) :
    taylorSeries (∑ i ∈ s, f i) a = ∑ i ∈ s, taylorSeries (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : AnalyticAt 𝕜 (∑ j ∈ s, f j) a := by
      simpa only [← Finset.sum_fn] using
        Finset.analyticAt_sum s fun j hj ↦ hf j (mem_insert_of_mem hj)
    rw [sum_insert hi, sum_insert hi, taylorSeries_add (hf i (mem_insert_self i s)) hs,
      ih fun j hj ↦ hf j (mem_insert_of_mem hj)]

/-- The Taylor series of a finite product of functions analytic at `a` is the product of their
Taylor series. -/
theorem taylorSeries_prod {ι : Type*} {B : Type*} [NormedCommRing B] [NormedAlgebra 𝕜 B]
    (s : Finset ι) {f : ι → 𝕜 → B} (hf : ∀ i ∈ s, AnalyticAt 𝕜 (f i) a) :
    taylorSeries (∏ i ∈ s, f i) a = ∏ i ∈ s, taylorSeries (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty, Pi.one_def, taylorSeries_const, map_one]
  | insert i s hi ih =>
    have hs : AnalyticAt 𝕜 (∏ j ∈ s, f j) a :=
      Finset.analyticAt_prod s fun j hj ↦ hf j (mem_insert_of_mem hj)
    rw [prod_insert hi, prod_insert hi, taylorSeries_mul (hf i (mem_insert_self i s)) hs,
      ih fun j hj ↦ hf j (mem_insert_of_mem hj)]

/-- **Uniqueness of Taylor expansions.** Two functions analytic at `a` have the same Taylor series
at `a` if and only if they agree on a neighbourhood of `a`. -/
theorem taylorSeries_inj (hf : AnalyticAt 𝕜 f a) (hg : AnalyticAt 𝕜 g a) :
    taylorSeries f a = taylorSeries g a ↔ f =ᶠ[𝓝 a] g := by
  refine ⟨fun h ↦ ?_, taylorSeries_congr⟩
  obtain ⟨p, hp⟩ := hf.sub hg
  have hp0 : p = 0 := funext fun n ↦ by
    rw [FormalMultilinearSeries.zero_apply, ← FormalMultilinearSeries.coeff_eq_zero,
      ← hp.coeff_taylorSeries, taylorSeries_sub hf hg, h, sub_self, map_zero]
  filter_upwards [(hp0 ▸ hp).eventually_eq_zero] with z hz
  exact sub_eq_zero.1 hz

end TauCeti

/-- A function analytic at `a` is, near `a`, the sum of its Taylor series at `a`:
`f z = ∑ₙ (z - a)ⁿ aₙ`, where `aₙ` is the `n`-th coefficient of `TauCeti.taylorSeries f a`. -/
theorem AnalyticAt.eventually_hasSum_taylorSeries (hf : AnalyticAt 𝕜 f a) :
    ∀ᶠ z in 𝓝 a, HasSum
      (fun n ↦ (z - a) ^ n • PowerSeries.coeff n (TauCeti.taylorSeries f a)) (f z) := by
  obtain ⟨p, hp⟩ := hf
  simpa only [hp.coeff_taylorSeries] using hasFPowerSeriesAt_iff'.1 hp

/-- **Identity theorem from formal Taylor series.** Two globally analytic functions `f, g : 𝕜 → A`
on a preconnected normed field `𝕜` with the same formal Taylor series at `a : 𝕜` are equal
everywhere. -/
theorem AnalyticOnNhd.eq_of_taylorSeries_eq [PreconnectedSpace 𝕜]
    (hf : AnalyticOnNhd 𝕜 f Set.univ) (hg : AnalyticOnNhd 𝕜 g Set.univ)
    (h : TauCeti.taylorSeries f a = TauCeti.taylorSeries g a) : f = g :=
  hf.eq_of_eventuallyEq hg ((TauCeti.taylorSeries_inj (hf a trivial) (hg a trivial)).mp h)

/-- If the Taylor series of `g` at `b` is the image under a ring homomorphism `σ` of the Taylor
series of `f` at `a`, then `g b = σ (f a)`. -/
theorem TauCeti.apply_eq_of_taylorSeries_eq_map {𝕜' B : Type*} [NontriviallyNormedField 𝕜']
    [NormedRing B] [NormedAlgebra 𝕜' B] {f : 𝕜 → A} {g : 𝕜' → B} {a : 𝕜} {b : 𝕜'} {σ : A →+* B}
    (h : TauCeti.taylorSeries g b = PowerSeries.map σ (TauCeti.taylorSeries f a)) :
    g b = σ (f a) := by
  simpa only [PowerSeries.coeff_map, TauCeti.coeff_taylorSeries, Function.iterate_zero, id_eq] using
    congrArg (PowerSeries.coeff 0) h

/-- Linear independence transfers along Taylor-series conjugation for globally analytic `f` and
locally analytic `g`. -/
theorem TauCeti.linearIndependent_of_taylorSeries_eq_map {𝕜' ι : Type*} [PreconnectedSpace 𝕜]
    [NontriviallyNormedField 𝕜'] {f : ι → 𝕜 → 𝕜} {g : ι → 𝕜' → 𝕜'} {a : 𝕜} {b : 𝕜'}
    {σ : 𝕜 →+* 𝕜'} (hf : ∀ i, AnalyticOnNhd 𝕜 (f i) Set.univ) (hg : ∀ i, AnalyticAt 𝕜' (g i) b)
    (hli : LinearIndependent 𝕜 f)
    (hser : ∀ i, TauCeti.taylorSeries (g i) b = PowerSeries.map σ (TauCeti.taylorSeries (f i) a)) :
    LinearIndependent 𝕜' g := by
  rw [linearIndependent_iff']
  intro s c hc
  have hli_coeff : LinearIndependent 𝕜 (fun (i : s) (k : ℕ) ↦
      PowerSeries.coeff k (TauCeti.taylorSeries (f i) a)) := by
    refine Fintype.linearIndependent_iff.2 fun d hd i ↦ ?_
    have hcomb : ∑ j : s, d j • f j = 0 := by
      refine AnalyticOnNhd.eq_of_taylorSeries_eq (a := a)
        (fun z _ ↦ Finset.analyticAt_sum Finset.univ fun j _ ↦
          analyticAt_const.smul (hf j z trivial))
        (fun _ _ ↦ analyticAt_const) ?_
      ext k
      rw [TauCeti.taylorSeries_sum (f := fun j : s ↦ d j • f j) Finset.univ
          fun j _ ↦ analyticAt_const.smul (hf j a trivial), map_sum, TauCeti.taylorSeries_zero,
        map_zero]
      simpa only [TauCeti.taylorSeries_const_smul _ (hf _ a trivial), PowerSeries.coeff_C_mul,
        smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun hd k
    exact Fintype.linearIndependent_iff.1 (hli.comp Subtype.val Subtype.val_injective) d hcomb i
  obtain ⟨K, hK⟩ := hli_coeff.exists_finset_linearIndependent_restrict
  have hK' : LinearIndependent 𝕜' (fun (i : s) (k : K) ↦
      σ (PowerSeries.coeff k (TauCeti.taylorSeries (f i) a))) := by
    let : Algebra 𝕜 𝕜' := σ.toAlgebra
    simpa only [RingHom.algebraMap_toAlgebra, Function.comp_def] using
      (TauCeti.linearIndependent_algebraMap_comp_iff_of_field (K := 𝕜) (S := 𝕜')).2 hK
  have hc' : ∑ i : s, c i • (fun k : K ↦
      σ (PowerSeries.coeff k (TauCeti.taylorSeries (f i) a))) = 0 := by
    ext k
    have h0 := congrArg (PowerSeries.coeff (k : ℕ)) <|
      (TauCeti.taylorSeries_sum (f := fun i ↦ c i • g i) s
        fun i _ ↦ analyticAt_const.smul (hg i)).symm.trans (by rw [hc, TauCeti.taylorSeries_zero])
    simp only [map_sum, TauCeti.taylorSeries_const_smul _ (hg _), PowerSeries.coeff_C_mul, hser,
      PowerSeries.coeff_map, map_zero] at h0
    rw [Finset.sum_apply, Pi.zero_apply, ← h0]
    simpa only [Pi.smul_apply, smul_eq_mul] using Finset.sum_coe_sort s
      (fun x ↦ c x * σ ((PowerSeries.coeff (k : ℕ)) (TauCeti.taylorSeries (f x) a)))
  exact fun i hi ↦ Fintype.linearIndependent_iff.1 hK' (fun j : s ↦ c j) hc' ⟨i, hi⟩

/-- The `n`-th Taylor coefficient of a function analytic at `a`, multiplied by `n!`, is its `n`-th
iterated derivative at `a`. -/
theorem AnalyticAt.factorial_smul_coeff_taylorSeries [CompleteSpace A] (hf : AnalyticAt 𝕜 f a)
    (n : ℕ) :
    n.factorial • PowerSeries.coeff n (TauCeti.taylorSeries f a) = iteratedDeriv n f a := by
  obtain ⟨p, hp⟩ := hf
  rw [hp.coeff_taylorSeries, hp.factorial_smul_coeff]

/-- In characteristic zero, the `n`-th coefficient of `TauCeti.taylorSeries f a` for an analytic
function `f : 𝕜 → A` into a complete normed `𝕜`-algebra `A` is
`(n! : 𝕜)⁻¹ • iteratedDeriv n f a`. -/
theorem AnalyticAt.coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv [CompleteSpace A]
    [CharZero 𝕜] (hf : AnalyticAt 𝕜 f a) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries f a) =
      (n.factorial : 𝕜)⁻¹ • iteratedDeriv n f a := by
  have h := hf.factorial_smul_coeff_taylorSeries n
  have hfac : (n.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← h, ← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ hfac]

/-- In characteristic zero, if `f : E × 𝕜 → A` is jointly analytic at `p` and `A` is complete,
then the `n`-th Taylor coefficient of the slice `y ↦ f (x, y)` at `p.2` is analytic in `x` at
`p.1`. -/
theorem AnalyticAt.curry_left_coeff_taylorSeries_snd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CharZero 𝕜] [CompleteSpace A] {f : E × 𝕜 → A} {p : E × 𝕜}
    (hf : AnalyticAt 𝕜 f p) (n : ℕ) :
    AnalyticAt 𝕜 (fun x : E ↦ PowerSeries.coeff n (TauCeti.taylorSeries (fun y ↦ f (x, y)) p.2))
      p.1 := by
  refine ((analyticAt_const (v := (n.factorial : 𝕜)⁻¹)).smul
    (hf.curry_left_iteratedDeriv_snd n)).congr ?_
  have hnear : ∀ᶠ x in 𝓝 p.1, AnalyticAt 𝕜 f (x, p.2) :=
    ((continuous_id.prodMk continuous_const).tendsto p.1).eventually hf.eventually_analyticAt
  filter_upwards [hnear] with x hx
  exact (hx.curry_right.coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv n).symm

/-- For an analytic function `f : 𝕜 → L` into a complete characteristic-zero normed field `L` over
`𝕜`, the `n`-th coefficient of `TauCeti.taylorSeries f a` is `iteratedDeriv n f a / n!`. -/
theorem AnalyticAt.coeff_taylorSeries_eq_iteratedDeriv_div {L : Type*} [NormedField L]
    [NormedAlgebra 𝕜 L] [CompleteSpace L] [CharZero L] {f : 𝕜 → L} (hf : AnalyticAt 𝕜 f a)
    (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries f a) = iteratedDeriv n f a / (n.factorial : L) := by
  have : CharZero 𝕜 := RingHom.charZero (algebraMap 𝕜 L)
  rw [hf.coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv n, Algebra.smul_def, map_inv₀,
    map_natCast, div_eq_inv_mul]

/-- Evaluating a polynomial `P : Polynomial B` on a function `f : 𝕜 → B` analytic at `a`
corresponds to evaluating `P` on `TauCeti.taylorSeries f a` in `PowerSeries B`. -/
@[simp]
theorem AnalyticAt.taylorSeries_eval {B : Type*} [NormedCommRing B] [NormedAlgebra 𝕜 B]
    {f : 𝕜 → B} (hf : AnalyticAt 𝕜 f a) (P : Polynomial B) :
    TauCeti.taylorSeries (fun z ↦ P.eval (f z)) a =
      Polynomial.aeval (TauCeti.taylorSeries f a) P := by
  have h_ana : ∀ Q : Polynomial B, AnalyticAt 𝕜 (fun z ↦ Q.eval (f z)) a := fun Q ↦ by
    simpa only [Polynomial.coe_aeval_eq_eval] using hf.aeval_polynomial Q
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, map_add, ← hp, ← hq]
    exact TauCeti.taylorSeries_add (h_ana p) (h_ana q)
  | monomial n c =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial, PowerSeries.algebraMap_eq]
    have hfun : (fun z ↦ c * f z ^ n) = (fun _ ↦ c) * f ^ n :=
      funext fun z ↦ by simp [Pi.mul_apply, Pi.pow_apply]
    rw [hfun, TauCeti.taylorSeries_mul analyticAt_const (hf.pow n),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hf]

namespace TauCeti

open PowerSeries in
/-- The first `l` Taylor coefficients at `a` of `∑ i < l, (z - a) ^ i * x i` are the `x i`. -/
theorem coeff_taylorSeries_sum_range (a : 𝕜) (x : ℕ → 𝕜) {l s : ℕ} (hs : s < l) :
    coeff s (taylorSeries (fun z ↦ ∑ i ∈ Finset.range l, (z - a) ^ i * x i) a) = x s := by
  have ha : AnalyticAt 𝕜 (fun z ↦ z - a) a := by fun_prop
  have h := ha.taylorSeries_eval (∑ i ∈ Finset.range l, Polynomial.monomial i (x i))
  simp only [taylorSeries_sub_const, Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_sum,
    Polynomial.aeval_monomial, algebraMap_eq] at h
  simp [mul_comm _ (x _), h, coeff_X_pow, hs]

open PowerSeries in
/-- The polar part at `a` of the product of `(z - a)⁻ˡ ∑ i < l, (z - a) ^ i * x i` with an analytic
function `g`, in terms of the `x i` and the Taylor coefficients of `g`. -/
theorem exists_analyticAt_inv_pow_mul_eq (x : ℕ → 𝕜) (l : ℕ) {g : 𝕜 → 𝕜} {a : 𝕜}
    (hg : AnalyticAt 𝕜 g a) :
    ∃ ρ : 𝕜 → 𝕜, AnalyticAt 𝕜 ρ a ∧ ∀ z ≠ a,
      (∑ i ∈ Finset.range l, (z - a) ^ i * x i) * ((z - a) ^ l)⁻¹ * g z =
        ∑ k ∈ Finset.Icc 1 l, ((z - a) ^ k)⁻¹ *
          ∑ i ∈ Finset.range (l - k + 1), x i * coeff (l - k - i) (taylorSeries g a) + ρ z := by
  let p : 𝕜 → 𝕜 := fun z ↦ ∑ i ∈ Finset.range l, (z - a) ^ i * x i
  have hp : AnalyticAt 𝕜 p a := by fun_prop
  have hcoeff {s : ℕ} (hs : s < l) : coeff s (taylorSeries (p * g) a) =
      ∑ i ∈ Finset.range (s + 1), x i * coeff (s - i) (taylorSeries g a) := by
    rw [taylorSeries_mul hp hg, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      fun i j ↦ coeff i (taylorSeries p a) * coeff j (taylorSeries g a)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [coeff_taylorSeries_sum_range a x (by grind)]
  refine ⟨_, (hp.mul hg).iterate_dslope a l, fun z hz ↦ ?_⟩
  have split := inv_pow_sub_mul_eq_eval_inv_sub_add (p * g) l hz
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, ← coeff_taylorSeries, inv_pow] at split
  refine Eq.trans (b := ((z - a) ^ l)⁻¹ * (p * g) z) ?_ ?_
  · simp only [p, Pi.mul_apply]
    ac_rfl
  rw [split]
  congr 1
  have hreflect := Finset.sum_Ico_reflect
    (fun k ↦ ((z - a) ^ k)⁻¹ * coeff (l - k) (taylorSeries (p * g) a)) 0
    (Nat.le_succ l)
  simp only [← Finset.range_eq_Ico, Nat.add_sub_cancel_left, Nat.sub_zero,
    Finset.Ico_add_one_right_eq_Icc] at hreflect
  refine Eq.trans ?_ (hreflect.trans ?_)
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Nat.sub_sub_self (Finset.mem_range.mp hi).le, mul_comm]
  · exact Finset.sum_congr rfl fun k hk ↦ congrArg (_ * ·) (hcoeff (by grind))

/-- The Taylor series at `0` of the function defined by a polynomial is the polynomial itself, with
its coefficients mapped to `𝕜`. -/
@[simp]
theorem taylorSeries_aeval_zero {K : Type*} [CommSemiring K] [Algebra K 𝕜] (P : Polynomial K) :
    taylorSeries (fun z : 𝕜 ↦ Polynomial.aeval z P) 0 =
      (P : PowerSeries K).map (algebraMap K 𝕜) := by
  have h := (analyticAt_id (𝕜 := 𝕜) (z := 0)).taylorSeries_eval (P.map (algebraMap K 𝕜))
  rw [Function.id_def, taylorSeries_id] at h
  simpa [Polynomial.eval_map_algebraMap, Polynomial.aeval_def, PowerSeries.algebraMap_eq,
    Polynomial.eval₂_C_X_eq_coe, Polynomial.polynomial_map_coe] using h

/-- Formal differentiation of the Taylor series of an analytic function `f : 𝕜 → B` at `a` gives
the Taylor series of `deriv f` at `a`. -/
@[simp]
theorem derivative_taylorSeries {B : Type*} [NormedCommRing B] [NormedAlgebra 𝕜 B]
    [CompleteSpace B] {f : 𝕜 → B} (hf : AnalyticAt 𝕜 f a) :
    PowerSeries.derivative (taylorSeries f a) = taylorSeries (deriv f) a := by
  obtain ⟨p, r, hp⟩ := hf
  have hderiv : HasFPowerSeriesAt (deriv f)
      ((ContinuousLinearMap.apply 𝕜 B (1 : 𝕜)).compFormalMultilinearSeries p.derivSeries) a :=
    ((ContinuousLinearMap.apply 𝕜 B (1 : 𝕜)).comp_hasFPowerSeriesOnBall hp.fderiv).hasFPowerSeriesAt
  ext n
  rw [PowerSeries.coeff_derivative, hp.hasFPowerSeriesAt.coeff_taylorSeries,
    hderiv.coeff_taylorSeries]
  have h1 : ((ContinuousLinearMap.apply 𝕜 B (1 : 𝕜)).compFormalMultilinearSeries
      p.derivSeries).coeff n = (p.derivSeries.coeff n) 1 := by
    simp only [FormalMultilinearSeries.coeff, ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply]
  rw [h1, FormalMultilinearSeries.derivSeries_coeff_one, nsmul_eq_mul,
    mul_comm ((n + 1 : ℕ) : B), Nat.cast_add, Nat.cast_one]

/-- **Taylor series of a composition.** If `φ` is analytic at `a` and `F` is analytic at `φ a`,
the Taylor series of `F ∘ φ` at `a` is obtained by substituting the Taylor series of `φ - φ a` at
`a`, which has constant coefficient `0`, into the Taylor series of `F` at `φ a`. -/
theorem taylorSeries_comp {F φ : 𝕜 → 𝕜} (hF : AnalyticAt 𝕜 F (φ a)) (hφ : AnalyticAt 𝕜 φ a) :
    taylorSeries (F ∘ φ) a =
      (taylorSeries F (φ a)).subst (taylorSeries φ a - PowerSeries.C (φ a)) := by
  set b := φ a
  set ψ := taylorSeries φ a - PowerSeries.C b
  have hψ0 : PowerSeries.constantCoeff ψ = 0 := by simp [ψ, b]
  have hψ : PowerSeries.HasSubst ψ := .of_constantCoeff_zero' hψ0
  set u : 𝕜 → 𝕜 := φ - fun _ ↦ b
  have hu : AnalyticAt 𝕜 u a := hφ.sub analyticAt_const
  have hTu : taylorSeries u a = ψ := by
    rw [taylorSeries_sub hφ analyticAt_const, taylorSeries_const]
  -- A product with `ψ ^ (n + 1)` has vanishing coefficients below `n + 1`.
  have hcoeff : ∀ n (S : PowerSeries 𝕜), PowerSeries.coeff n (ψ ^ (n + 1) * S) = 0 := fun n S ↦
    PowerSeries.X_pow_dvd_iff.1 ((pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 hψ0) _).mul_right S)
      n (Nat.lt_succ_self n)
  ext n
  set c : ℕ → 𝕜 := fun j ↦ (swap dslope b)^[j] F b
  set D := (swap dslope b)^[n + 1] F
  -- Function side: Taylor's formula for `F` around `b`, to order `n + 1`, composed with `φ`.
  have hFφ : F ∘ φ = ∑ j ∈ range (n + 1), (fun _ ↦ c j) * u ^ j + u ^ (n + 1) * (D ∘ φ) := by
    funext z
    simpa [u, c, D, Finset.sum_apply, mul_comm] using
      (sum_add_pow_sub_smul_iterate_dslope F b (φ z) (n + 1)).symm
  have hD : AnalyticAt 𝕜 (D ∘ φ) a := (hF.iterate_dslope b (n + 1)).comp hφ
  have hL : taylorSeries (F ∘ φ) a =
      ∑ j ∈ range (n + 1), PowerSeries.C (c j) * ψ ^ j + ψ ^ (n + 1) * taylorSeries (D ∘ φ) a := by
    rw [hFφ, taylorSeries_add (Finset.analyticAt_sum _ fun j _ ↦ analyticAt_const.mul (hu.pow j))
      ((hu.pow _).mul hD), taylorSeries_sum _ fun j _ ↦ analyticAt_const.mul (hu.pow j),
      taylorSeries_mul (hu.pow _) hD, taylorSeries_pow hu, hTu]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [taylorSeries_mul analyticAt_const (hu.pow j), taylorSeries_const, taylorSeries_pow hu, hTu]
  -- Formal side: the Taylor series of `F` agrees with its truncation up to a multiple of
  -- `X ^ (n + 1)`.
  obtain ⟨Q, hQ⟩ : PowerSeries.X ^ (n + 1) ∣
      taylorSeries F b - ∑ j ∈ range (n + 1), PowerSeries.C (c j) * PowerSeries.X ^ j := by
    refine PowerSeries.X_pow_dvd_iff.2 fun k hk ↦ ?_
    simp [map_sum, Finset.mem_range.2 hk, c]
  have hR : (taylorSeries F b).subst ψ =
      ∑ j ∈ range (n + 1), PowerSeries.C (c j) * ψ ^ j + ψ ^ (n + 1) * Q.subst ψ := by
    rw [eq_add_of_sub_eq hQ, ← PowerSeries.coe_substAlgHom hψ]
    simp only [map_add, map_sum, map_mul, map_pow, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_C]
    exact add_comm _ _
  rw [hL, hR, map_add, map_add, hcoeff, hcoeff]

/-- Left rescaling of a scalar analytic function corresponds to `PowerSeries.rescale` on its Taylor
series. -/
theorem taylorSeries_comp_mul_left {f : 𝕜 → 𝕜} {c : 𝕜} (hf : AnalyticAt 𝕜 f (c * a)) :
    taylorSeries (fun z ↦ f (c * z)) a = PowerSeries.rescale c (taylorSeries f (c * a)) := by
  have hφ : AnalyticAt 𝕜 (fun z : 𝕜 ↦ c * z) a := analyticAt_const.mul analyticAt_id
  have h := taylorSeries_comp hf hφ
  have hsub : taylorSeries (fun z : 𝕜 ↦ c * z) a - PowerSeries.C (c * a) = c • PowerSeries.X := by
    have hfun : (fun z : 𝕜 ↦ c * z) = (fun _ ↦ c) * (fun z ↦ z - a) + fun _ ↦ c * a :=
      funext fun z ↦ by simp [Pi.add_apply, Pi.mul_apply, mul_sub]
    have hmul : AnalyticAt 𝕜 ((fun _ ↦ c) * (fun z ↦ z - a)) a :=
      analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
    rw [hfun, taylorSeries_add hmul analyticAt_const,
      taylorSeries_mul analyticAt_const (analyticAt_id.sub analyticAt_const),
      taylorSeries_const, taylorSeries_const, taylorSeries_sub_const]
    simp [PowerSeries.smul_eq_C_mul]
  simpa only [Function.comp_def, hsub, PowerSeries.rescale_eq_subst] using h

/-- `TauCeti.taylorSeries_comp_mul_left` at the origin: the Taylor series at `0` of
`z ↦ f (c * z)` is `PowerSeries.rescale c` of that of `f`. -/
theorem taylorSeries_comp_mul_left_zero {f : 𝕜 → 𝕜} {c : 𝕜} (hf : AnalyticAt 𝕜 f 0) :
    taylorSeries (fun z ↦ f (c * z)) 0 = PowerSeries.rescale c (taylorSeries f 0) := by
  simpa using taylorSeries_comp_mul_left (a := 0) (c := c) (by simpa using hf)

/-- The Taylor series at `0` of the affine function `z ↦ b + c z` is `b + c X`. -/
@[simp]
theorem taylorSeries_const_add_const_mul_zero (b c : 𝕜) :
    taylorSeries (fun z ↦ b + c * z) 0 =
      PowerSeries.C b + PowerSeries.C c * PowerSeries.X := by
  have hid : AnalyticAt 𝕜 (fun z : 𝕜 ↦ z) 0 := analyticAt_id
  have h := taylorSeries_add (analyticAt_const (v := b)) (analyticAt_const (v := c) |>.mul hid)
  rwa [taylorSeries_const, taylorSeries_mul analyticAt_const hid, taylorSeries_const,
    taylorSeries_id] at h

section TaylorMatrix

open Matrix PowerSeries

variable {ι κ B : Type*} [NormedRing B] [NormedAlgebra 𝕜 B]

/-- The matrix of entrywise Taylor series at `a`. -/
def taylorMatrix (A : 𝕜 → Matrix ι κ B) (a : 𝕜) : Matrix ι κ B⟦X⟧ :=
  Matrix.of fun i j ↦ taylorSeries (fun z ↦ A z i j) a

/-- The Taylor matrix is obtained by taking a Taylor series in each entry. -/
theorem taylorMatrix_def (A : 𝕜 → Matrix ι κ B) (a : 𝕜) :
    taylorMatrix A a = Matrix.of fun i j ↦ taylorSeries (fun z ↦ A z i j) a := (rfl)

/-- The entries of the Taylor matrix are scalar-variable Taylor series. -/
@[simp]
theorem taylorMatrix_apply (A : 𝕜 → Matrix ι κ B) (a : 𝕜) (i : ι) (j : κ) :
    taylorMatrix A a i j = taylorSeries (fun z ↦ A z i j) a := by
  rw [taylorMatrix_def, of_apply]

/-- The leading term of the Taylor matrix is the value at `a`. -/
@[simp]
theorem map_constantCoeff_taylorMatrix (A : 𝕜 → Matrix ι κ B) (a : 𝕜) :
    (taylorMatrix A a).map constantCoeff = A a := by
  ext i j
  simp

/-- The Taylor matrix of a constant matrix is constant. -/
@[simp]
theorem taylorMatrix_const (A : Matrix ι κ B) (a : 𝕜) :
    taylorMatrix (fun _ : 𝕜 ↦ A) a = A.map C := by
  ext i j
  simp

/-- The order-`j` Taylor coefficient of each entry at `a`. -/
def taylorCoeff (F : 𝕜 → Matrix ι κ B) (a : 𝕜) (j : ℕ) : Matrix ι κ B :=
  (taylorMatrix F a).map (coeff j)

/-- The coefficient matrix is formed by taking the same coefficient in each entry. -/
theorem taylorCoeff_def (F : 𝕜 → Matrix ι κ B) (a : 𝕜) (j : ℕ) :
    taylorCoeff F a j = (taylorMatrix F a).map (coeff j) := (rfl)

@[simp]
theorem taylorCoeff_apply (F : 𝕜 → Matrix ι κ B) (a : 𝕜) (j : ℕ) (r : ι) (c : κ) :
    taylorCoeff F a j r c = coeff j (taylorSeries (fun z ↦ F z r c) a) := by
  rw [taylorCoeff_def, Matrix.map_apply, taylorMatrix_apply]

/-- For an analytic entry in characteristic zero the coefficient is its normalized derivative. -/
theorem taylorCoeff_apply_eq_iteratedDeriv_div {L : Type*} [NormedField L]
    [NormedAlgebra 𝕜 L] [CompleteSpace L] [CharZero L]
    (F : 𝕜 → Matrix ι κ L) {a : 𝕜} {r : ι} {c : κ}
    (h : AnalyticAt 𝕜 (fun z ↦ F z r c) a) (j : ℕ) :
    taylorCoeff F a j r c = iteratedDeriv j (fun z ↦ F z r c) a / (j.factorial : L) := by
  rw [taylorCoeff_apply, h.coeff_taylorSeries_eq_iteratedDeriv_div]

@[simp]
theorem taylorCoeff_zero (F : 𝕜 → Matrix ι κ B) (a : 𝕜) : taylorCoeff F a 0 = F a := by
  ext
  rw [taylorCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries]

@[simp]
theorem taylorCoeff_transpose (F : 𝕜 → Matrix ι κ B) (a : 𝕜) (j : ℕ) :
    taylorCoeff (fun z ↦ (F z)ᵀ) a j = (taylorCoeff F a j)ᵀ := by
  ext
  simp

/-- The Taylor series of the entries of a matrix-vector product of analytic functions are the
entries of the product of the Taylor matrix with the vector of Taylor series. -/
theorem taylorSeries_mulVec [Fintype κ] {F : 𝕜 → Matrix ι κ B} {x : 𝕜 → κ → B} {r : ι}
    (hF : ∀ c, AnalyticAt 𝕜 (fun z ↦ F z r c) a) (hx : ∀ c, AnalyticAt 𝕜 (fun z ↦ x z c) a) :
    taylorSeries (fun z ↦ (F z *ᵥ x z) r) a =
      (taylorMatrix F a *ᵥ fun c ↦ taylorSeries (fun z ↦ x z c) a) r := by
  have he : (fun z ↦ (F z *ᵥ x z) r) =
      ∑ c, (fun z ↦ F z r c) * fun z ↦ x z c := by
    funext z
    simp only [Matrix.mulVec_apply_eq_sum, Finset.sum_apply, Pi.mul_apply]
  rw [he, taylorSeries_sum _ fun c _ ↦ (hF c).mul (hx c)]
  simp only [mulVec, dotProduct, taylorMatrix_apply, taylorSeries_mul (hF _) (hx _)]

end TaylorMatrix

end TauCeti
