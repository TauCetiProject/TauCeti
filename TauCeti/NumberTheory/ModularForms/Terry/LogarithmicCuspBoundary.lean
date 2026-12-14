/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
public import TauCeti.Analysis.Complex.UpperHalfPlane.CuspCoordinate
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Logarithmic vector-valued cusp blocks

This file packages a convergent vector-valued Laurent germ in a canonical form and studies the
boundedness and limiting behaviour of the associated logarithmic cusp block on one fundamental
vertical strip.  The canonical form records the pole order explicitly, so the absence of negative
coefficients is exactly the assertion that this order is zero.
-/

public section

open Filter Function Set Topology
open scoped UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- A normally convergent vector Laurent germ, written as a power series divided by a fixed power
of the local parameter.  When the pole order is positive, the numerator is required to have
nonzero constant coefficient; this makes the representation canonical. -/
structure VectorLaurentGerm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] where
  /-- The number of possible negative powers. -/
  poleOrder : ℕ
  /-- The analytic numerator of the Laurent germ. -/
  numerator : ℂ → V
  /-- The normally convergent power series of the numerator. -/
  series : FormalMultilinearSeries ℂ ℂ V
  hasFPowerSeries : HasFPowerSeriesAt numerator series 0
  leadingCoeff_ne_zero : poleOrder ≠ 0 → numerator 0 ≠ 0

namespace VectorLaurentGerm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The actual function represented by a vector Laurent germ away from the origin. -/
@[expose] noncomputable def toFun (g : VectorLaurentGerm V) (q : ℂ) : V :=
  q⁻¹ ^ g.poleOrder • g.numerator q

/-- The defining formula for the actual function represented by a vector Laurent germ. -/
theorem toFun_def (g : VectorLaurentGerm V) (q : ℂ) :
    g.toFun q = q⁻¹ ^ g.poleOrder • g.numerator q := rfl

/-- The coefficient of exponent `n` in the Laurent expansion. -/
noncomputable def coeff (g : VectorLaurentGerm V) (n : ℤ) : V :=
  if _h : 0 ≤ n + g.poleOrder then g.series.coeff (n + g.poleOrder).toNat else 0

/-- A canonical Laurent germ has no negative coefficients exactly when its pole order is zero. -/
@[expose] def HasNoNegativeCoefficients (g : VectorLaurentGerm V) : Prop := g.poleOrder = 0

/-- The constant Laurent coefficient. -/
@[expose] noncomputable def constantCoeff (g : VectorLaurentGerm V) : V :=
  g.series.coeff g.poleOrder

theorem series_coeff_zero (g : VectorLaurentGerm V) : g.series.coeff 0 = g.numerator 0 := by
  change g.series 0 (fun _ ↦ (1 : ℂ)) = g.numerator 0
  exact g.hasFPowerSeries.coeff_zero (fun _ ↦ (1 : ℂ))

theorem coeff_eq_zero_of_lt_neg_poleOrder (g : VectorLaurentGerm V) {n : ℤ}
    (hn : n < -(g.poleOrder : ℤ)) : g.coeff n = 0 := by
  have hnot : ¬0 ≤ n + (g.poleOrder : ℤ) := by omega
  simp [coeff, hnot]

theorem coeff_neg_poleOrder (g : VectorLaurentGerm V) :
    g.coeff (-(g.poleOrder : ℤ)) = g.numerator 0 := by
  simp [coeff, series_coeff_zero]

theorem hasNoNegativeCoefficients_iff (g : VectorLaurentGerm V) :
    g.HasNoNegativeCoefficients ↔ ∀ n < 0, g.coeff n = 0 := by
  constructor
  · intro hg n hn
    rw [HasNoNegativeCoefficients] at hg
    have hnot : ¬0 ≤ n + (g.poleOrder : ℤ) := by simpa [hg] using hn
    simp [coeff, hnot]
  · intro h
    by_contra hg
    have hpos : 0 < g.poleOrder := Nat.pos_of_ne_zero hg
    have hcast : (0 : ℤ) < g.poleOrder := by exact_mod_cast hpos
    have hneg : -(g.poleOrder : ℤ) < 0 := neg_neg_of_pos hcast
    exact g.leadingCoeff_ne_zero hg (g.coeff_neg_poleOrder.symm.trans (h _ hneg))

theorem eventually_hasSum (g : VectorLaurentGerm V) :
    ∀ᶠ q in 𝓝 0, HasSum (fun n : ℕ ↦ q ^ n • g.series.coeff n) (g.numerator q) := by
  simpa only [zero_add] using hasFPowerSeriesAt_iff.mp g.hasFPowerSeries

/-- The Laurent expansion is normally convergent on every sufficiently small punctured disc. -/
theorem eventually_summable_norm_toFun (g : VectorLaurentGerm V) :
    ∀ᶠ q : ℂ in 𝓝[≠] 0,
      Summable (fun n : ℕ ↦ ‖q⁻¹ ^ g.poleOrder •
        (q ^ n • g.series.coeff n)‖) := by
  rcases g.hasFPowerSeries with ⟨r, hr⟩
  have he : ∀ᶠ q : ℂ in 𝓝 0, q ∈ Metric.eball 0 r := Metric.eball_mem_nhds 0 hr.r_pos
  refine (he.filter_mono nhdsWithin_le_nhds).mono ?_
  intro q hq
  have hs : Summable (fun n : ℕ ↦ ‖g.series n (fun _ ↦ q)‖) :=
    g.series.summable_norm_apply (Metric.eball_subset_eball hr.r_le hq)
  have hs' : Summable (fun n : ℕ ↦ ‖q ^ n • g.series.coeff n‖) := by
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff] using hs
  simpa only [norm_smul] using hs'.mul_left ‖q⁻¹ ^ g.poleOrder‖

/-- A Laurent germ without negative coefficients tends to its constant coefficient. -/
theorem tendsto_toFun_zero_of_hasNoNegativeCoefficients (g : VectorLaurentGerm V)
    (hg : g.HasNoNegativeCoefficients) : Tendsto g.toFun (𝓝[≠] 0) (𝓝 g.constantCoeff) := by
  rw [HasNoNegativeCoefficients] at hg
  have hnum : Tendsto g.numerator (𝓝[≠] 0) (𝓝 (g.numerator 0)) :=
    g.hasFPowerSeries.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  convert hnum using 1
  · funext q
    simp [toFun, hg]
  · simp [constantCoeff, hg, series_coeff_zero]

/-- The analytic numerator differs from its value at zero by first order in the local
parameter. -/
theorem numerator_sub_zero_isBigO (g : VectorLaurentGerm V) :
    (fun q ↦ g.numerator q - g.numerator 0) =O[𝓝 0] fun q : ℂ ↦ ‖q‖ := by
  simpa [FormalMultilinearSeries.partialSum, series_coeff_zero] using
    g.hasFPowerSeries.isBigO_sub_partialSum_pow 1

end VectorLaurentGerm

section CuspBlock

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The filter approaching imaginary infinity while remaining in the standard width-`w`
fundamental vertical strip. -/
def fundamentalStripFilter (w : ℝ) : Filter ℍ :=
  _root_.UpperHalfPlane.atImInfty ⊓ 𝓟 {z : ℍ | z.re ∈ Icc 0 w}

/-- Uniform boundedness at large height on the standard width-`w` fundamental strip. -/
def IsBoundedOnFundamentalStrip (w : ℝ) (f : ℍ → V) : Prop :=
  BoundedAtFilter (fundamentalStripFilter w) f

/-- Convergence at large height, uniformly across the standard width-`w` fundamental strip. -/
def TendstoOnFundamentalStrip (w : ℝ) (f : ℍ → V) (a : V) : Prop :=
  Tendsto f (fundamentalStripFilter w) (𝓝 a)

/-- A positive-width fundamental strip contains points of arbitrarily large height. -/
theorem fundamentalStripFilter_neBot {w : ℝ} (hw : 0 < w) :
    (fundamentalStripFilter w).NeBot := by
  rw [fundamentalStripFilter, inf_principal_neBot_iff]
  intro s hs
  obtain ⟨A, hA⟩ := (_root_.UpperHalfPlane.atImInfty_mem s).mp hs
  let z : ℍ := UpperHalfPlane.mk ⟨w / 2, max A 0 + 1⟩ (by positivity)
  refine ⟨z, hA z ?_, ?_⟩
  · simp only [z, UpperHalfPlane.mk_im]
    linarith [le_max_left A 0]
  · change 0 ≤ w / 2 ∧ w / 2 ≤ w
    constructor <;> linarith

/-- The central vertical ray, truncated below height one so that it is defined on all reals. -/
noncomputable def verticalRay (x : ℝ) : ℍ :=
  UpperHalfPlane.mk ⟨0, max x 1⟩ (by positivity)

/-- The central vertical ray approaches imaginary infinity inside every positive-width standard
fundamental strip. -/
theorem tendsto_verticalRay_fundamentalStrip {w : ℝ} (hw : 0 < w) :
    Tendsto verticalRay atTop (fundamentalStripFilter w) := by
  rw [fundamentalStripFilter, tendsto_inf]
  constructor
  · rw [tendsto_def]
    intro s hs
    obtain ⟨A, hA⟩ := (_root_.UpperHalfPlane.atImInfty_mem s).mp hs
    filter_upwards [eventually_ge_atTop A] with x hx
    apply hA
    simp only [verticalRay, UpperHalfPlane.mk_im]
    exact hx.trans (le_max_left _ _)
  · rw [tendsto_principal]
    filter_upwards [] with x
    simp only [verticalRay, UpperHalfPlane.mk_re, mem_Icc]
    exact ⟨le_rfl, hw.le⟩

omit [NormedSpace ℂ V] [CompleteSpace V] in
/-- A function converging on a fundamental strip is bounded there at large height. -/
theorem TendstoOnFundamentalStrip.isBounded {w : ℝ} {f : ℍ → V} {a : V}
    (hf : TendstoOnFundamentalStrip w f a) : IsBoundedOnFundamentalStrip w f := by
  simpa only [TendstoOnFundamentalStrip, IsBoundedOnFundamentalStrip, BoundedAtFilter,
    Pi.one_def] using hf.isBigO_one ℝ

/-- A Laurent germ without a pole converges uniformly to its constant coefficient after
substitution of the cusp parameter on the fundamental strip. -/
theorem VectorLaurentGerm.tendsto_onFundamentalStrip {w : ℝ} (hw : 0 < w)
    (g : VectorLaurentGerm V) (hg : g.HasNoNegativeCoefficients) :
    TendstoOnFundamentalStrip w
      (fun z ↦ g.toFun (Function.Periodic.qParam w z.coe)) g.constantCoeff :=
  (g.tendsto_toFun_zero_of_hasNoNegativeCoefficients hg).comp
    ((tendsto_qParam_atImInfty hw).mono_left inf_le_left)

/-- After cusp substitution, a Laurent germ without a pole differs from its constant coefficient
by one full exponential order in the height. -/
theorem VectorLaurentGerm.toFun_sub_constantCoeff_isBigO {w : ℝ} (hw : 0 < w)
    (g : VectorLaurentGerm V) (hg : g.HasNoNegativeCoefficients) :
    (fun z : ℍ ↦ g.toFun (Function.Periodic.qParam w z.coe) - g.constantCoeff)
      =O[fundamentalStripFilter w] fun z ↦ Real.exp (-(2 * Real.pi / w) * z.im) := by
  have hq : Tendsto (fun z : ℍ ↦ Function.Periodic.qParam w z.coe)
      (fundamentalStripFilter w) (𝓝[≠] 0) :=
    (tendsto_qParam_atImInfty hw).mono_left inf_le_left
  have h := g.numerator_sub_zero_isBigO.comp_tendsto
    (hq.mono_right nhdsWithin_le_nhds)
  rw [VectorLaurentGerm.HasNoNegativeCoefficients] at hg
  have hbase :
      (fun z : ℍ ↦ g.numerator (Function.Periodic.qParam w z.coe) - g.numerator 0)
        =O[fundamentalStripFilter w] fun z ↦ ‖Function.Periodic.qParam w z.coe‖ := by
    exact h.congr (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h' :
      (fun z : ℍ ↦ g.toFun (Function.Periodic.qParam w z.coe) - g.constantCoeff)
        =O[fundamentalStripFilter w] fun z ↦ ‖Function.Periodic.qParam w z.coe‖ := by
    refine hbase.congr_left fun z ↦ ?_
    simp [VectorLaurentGerm.toFun, VectorLaurentGerm.constantCoeff, hg,
      VectorLaurentGerm.series_coeff_zero]
  refine h'.congr_right fun z ↦ ?_
  rw [Function.Periodic.norm_qParam]
  congr 1
  simp only [UpperHalfPlane.coe_im]
  ring

/-- The exact norm of the scalar exponential shift on the upper half-plane. -/
theorem norm_cuspScalarShift (w : ℝ) (r : ℂ) (z : ℍ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * r * z.coe / w)‖ =
      Real.exp (-2 * Real.pi * (r.re * z.im + r.im * z.re) / w) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
    mul_one, zero_sub]
  ring

/-- On the fundamental strip, the imaginary part of the shift contributes only a bounded
factor, while the real part gives the exact exponential height rate. -/
theorem cuspScalarShift_isBigO {w : ℝ} (hw : 0 < w) (r : ℂ) :
    (fun z : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * r * z.coe / w))
      =O[fundamentalStripFilter w]
        fun z ↦ Real.exp (-(2 * Real.pi * r.re / w) * z.im) := by
  let d : ℝ := 2 * Real.pi * r.im
  refine Asymptotics.IsBigO.of_bound (Real.exp |d|) ?_
  filter_upwards [mem_inf_of_right (mem_principal_self {z : ℍ | z.re ∈ Icc 0 w})]
    with z hz
  rw [norm_cuspScalarShift, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht0 : 0 ≤ z.re / w := div_nonneg hz.1 hw.le
  have ht1 : z.re / w ≤ 1 := (div_le_one hw).mpr hz.2
  have hbd : -(d * (z.re / w)) ≤ |d| := by
    by_cases hd : 0 ≤ d
    · have : -(d * (z.re / w)) ≤ 0 := neg_nonpos.mpr (mul_nonneg hd ht0)
      exact this.trans (abs_nonneg d)
    · rw [abs_of_neg (lt_of_not_ge hd)]
      nlinarith
  dsimp [d] at hbd
  calc
    -2 * Real.pi * (r.re * z.im + r.im * z.re) / w
        = -(2 * Real.pi * r.re / w) * z.im -
          (2 * Real.pi * r.im) * (z.re / w) := by field_simp; ring
    _ ≤ |2 * Real.pi * r.im| + -(2 * Real.pi * r.re / w) * z.im := by linarith

/-- Powers of the cusp parameter have their exact exponential decay rate. -/
theorem qParam_pow_isBigO {w : ℝ} (m : ℕ) :
    (fun z : ℍ ↦ Function.Periodic.qParam w z.coe ^ m)
      =O[fundamentalStripFilter w]
        fun z ↦ Real.exp (-(2 * Real.pi * m / w) * z.im) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [one_mul, norm_pow, Function.Periodic.norm_qParam, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_natCast_mul]
  simp only [UpperHalfPlane.coe_im]
  ring_nf
  rfl

/-- The exponential of the nilpotent part of a logarithmic cusp block. -/
noncomputable def nilpotentExponential (N : V →L[ℂ] V) (s : ℂ) : V →L[ℂ] V :=
  NormedSpace.exp (s • N)

omit [CompleteSpace V] in
/-- For an explicitly nilpotent endomorphism, its exponential is the expected finite polynomial. -/
theorem nilpotentExponential_eq_sum {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0) (s : ℂ) :
    nilpotentExponential N s =
      ∑ j ∈ Finset.range k, ((j.factorial : ℕ) : ℂ)⁻¹ • (s • N) ^ j := by
  rw [nilpotentExponential, NormedSpace.exp_eq_tsum ℂ]
  change (∑' n : ℕ, ((n.factorial : ℕ) : ℂ)⁻¹ • (s • N) ^ n) = _
  rw [tsum_eq_sum (s := Finset.range k)]
  intro n hn
  have hkn : k ≤ n := by simpa using hn
  rw [pow_eq_zero_of_le hkn]
  · simp
  · simp [smul_pow, hN]

omit [CompleteSpace V] in
/-- Pointwise, the nilpotent exponential is a finite vector-valued polynomial. -/
theorem nilpotentExponential_apply_eq_sum {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    (s : ℂ) (a : V) :
    nilpotentExponential N s a =
      ∑ j ∈ Finset.range k,
        (((j.factorial : ℕ) : ℂ)⁻¹ * s ^ j) • (N ^ j) a := by
  rw [nilpotentExponential_eq_sum hN]
  simp only [sum_apply, smul_apply, smul_pow]
  simp [smul_smul]

/-- A scalar projection of a nilpotent exponential orbit, as an ordinary complex polynomial. -/
noncomputable def nilpotentOrbitPolynomial (φ : StrongDual ℂ V) (N : V →L[ℂ] V)
    (a : V) (c : ℂ) (k : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range k,
    Polynomial.C ((((j.factorial : ℕ) : ℂ)⁻¹ * c ^ j) * φ ((N ^ j) a)) *
      Polynomial.X ^ j

omit [CompleteSpace V] in
theorem nilpotentOrbitPolynomial_eval {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    (φ : StrongDual ℂ V) (a : V) (c x : ℂ) :
    (nilpotentOrbitPolynomial φ N a c k).eval x =
      φ (nilpotentExponential N (c * x) a) := by
  rw [nilpotentExponential_apply_eq_sum hN, map_sum]
  change (Polynomial.evalRingHom x) (nilpotentOrbitPolynomial φ N a c k) = _
  rw [nilpotentOrbitPolynomial, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [smul_eq_mul]
  ring

omit [CompleteSpace V] in
/-- On a fundamental strip, the nilpotent exponential has at most polynomial growth in the
height. -/
theorem nilpotentExponential_isBigO_fundamentalStrip {w : ℝ} {N : V →L[ℂ] V}
    {k : ℕ} (hN : N ^ k = 0) :
    (fun z : ℍ ↦ nilpotentExponential N
      ((2 * Real.pi * Complex.I / w) * z.coe)) =O[fundamentalStripFilter w]
        fun z ↦ z.im ^ k := by
  let c : ℂ := 2 * Real.pi * Complex.I / w
  have hs : (fun z : ℍ ↦ c * z.coe) =O[fundamentalStripFilter w] fun z ↦ z.im :=
    (isBigO_coe_im_strip 0 w).const_mul_left c
  have hsN : (fun z : ℍ ↦ (c * z.coe) • N) =O[fundamentalStripFilter w] fun z ↦ z.im :=
    ((ContinuousLinearMap.toSpanSingleton ℂ N).isBigOTVS_fun_comp.isBigO.trans hs).congr_left
      (fun _ ↦ rfl)
  have him0 : ∀ᶠ z : ℍ in _root_.UpperHalfPlane.atImInfty, 1 ≤ z.im :=
    (_root_.UpperHalfPlane.atImInfty_mem {z : ℍ | 1 ≤ z.im}).mpr
      ⟨1, fun _ hz ↦ hz⟩
  have him : ∀ᶠ z : ℍ in fundamentalStripFilter w, 1 ≤ z.im :=
    him0.filter_mono inf_le_left
  rw [show (fun z : ℍ ↦ nilpotentExponential N (c * z.coe)) =
      fun z ↦ ∑ j ∈ Finset.range k,
        ((j.factorial : ℕ) : ℂ)⁻¹ • ((c * z.coe) • N) ^ j by
    funext z
    exact nilpotentExponential_eq_sum hN _]
  have hsum :
      (∑ j ∈ Finset.range k, (((j.factorial : ℕ) : ℂ)⁻¹) •
        (fun z : ℍ ↦ ((c * z.coe) • N) ^ j)) =O[fundamentalStripFilter w]
          fun z ↦ z.im ^ k :=
    Asymptotics.IsBigO.sum fun j hj ↦
      ((hsN.pow j).trans (Asymptotics.IsBigO.pow_of_le_right him
        (Nat.le_of_lt (Finset.mem_range.mp hj)))).const_smul_left
          (((j.factorial : ℕ) : ℂ)⁻¹)
  exact hsum.congr_left fun z ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply]

omit [CompleteSpace V] in
/-- Applying the nilpotent exponential to a convergent vector-valued function preserves its
polynomial height bound on a fundamental strip. -/
theorem nilpotentExponential_apply_isBigO_fundamentalStrip {w : ℝ} {N : V →L[ℂ] V}
    {k : ℕ} (hN : N ^ k = 0) {f : ℍ → V} {a : V}
    (hf : Tendsto f (fundamentalStripFilter w) (𝓝 a)) :
    (fun z : ℍ ↦ nilpotentExponential N
      ((2 * Real.pi * Complex.I / w) * z.coe) (f z)) =O[fundamentalStripFilter w]
        fun z ↦ z.im ^ k := by
  obtain ⟨C, hC⟩ := (nilpotentExponential_isBigO_fundamentalStrip hN).isBigOWith
  obtain ⟨D, hD⟩ := (hf.isBigO_one ℝ).isBigOWith
  rw [Asymptotics.isBigOWith_iff] at hC hD
  refine Asymptotics.IsBigO.of_bound (C * D) ?_
  filter_upwards [hC, hD] with z hzC hzD
  calc
    ‖nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe) (f z)‖
        ≤ ‖nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)‖ * ‖f z‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C * ‖z.im ^ k‖) * (D * ‖(1 : ℝ)‖) :=
      mul_le_mul hzC hzD (norm_nonneg _) ((norm_nonneg _).trans hzC)
    _ = (C * D) * ‖z.im ^ k‖ := by simp only [norm_one]; ring

omit [CompleteSpace V] in
/-- Pointwise application multiplies an operator-valued asymptotic bound by a vector-valued
asymptotic bound. -/
theorem continuousLinearMap_apply_isBigO {α : Type*} {l : Filter α}
    {A : α → V →L[ℂ] V} {f : α → V} {p q : α → ℝ}
    (hA : A =O[l] p) (hf : f =O[l] q) :
    (fun x ↦ A x (f x)) =O[l] fun x ↦ p x * q x := by
  obtain ⟨C, hC⟩ := hA.isBigOWith
  obtain ⟨D, hD⟩ := hf.isBigOWith
  rw [Asymptotics.isBigOWith_iff] at hC hD
  refine Asymptotics.IsBigO.of_bound (C * D) ?_
  filter_upwards [hC, hD] with x hxC hxD
  calc
    ‖A x (f x)‖ ≤ ‖A x‖ * ‖f x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C * ‖p x‖) * (D * ‖q x‖) :=
      mul_le_mul hxC hxD (norm_nonneg _) ((norm_nonneg _).trans hxC)
    _ = (C * D) * ‖p x * q x‖ := by rw [norm_mul]; ring

omit [CompleteSpace V] in
/-- The nilpotent exponential fixes every vector in the kernel of its generator. -/
theorem nilpotentExponential_apply_of_apply_eq_zero {N : V →L[ℂ] V} {k : ℕ}
    (hN : N ^ k = 0) {a : V} (ha : N a = 0) (s : ℂ) :
    nilpotentExponential N s a = a := by
  classical
  by_cases hk : k = 0
  · subst k
    have hone : (1 : V →L[ℂ] V) = 0 := by simpa using hN
    have ha0 : a = 0 := by
      simpa using congrArg (fun f : V →L[ℂ] V ↦ f a) hone
    simp [ha0]
  rw [nilpotentExponential_eq_sum hN]
  simp only [sum_apply, smul_apply, pow_apply_eq_iterate]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [Function.iterate_succ_apply, show (s • N) a = 0 by simp [ha]]
    rw [Function.iterate_fixed (f := ⇑(s • N)) (x := (0 : V)) (by simp) j]
    simp
  · simp [Nat.pos_of_ne_zero hk]

/-- The analytic remainder of a no-pole Laurent germ still tends to zero after multiplication by
the polynomially growing nilpotent exponential. -/
theorem nilpotentExponential_toFun_sub_constantCoeff_tendsto_zero {w : ℝ} (hw : 0 < w)
    {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0) (g : VectorLaurentGerm V)
    (hg : g.HasNoNegativeCoefficients) :
    Tendsto (fun z : ℍ ↦ nilpotentExponential N
      ((2 * Real.pi * Complex.I / w) * z.coe)
        (g.toFun (Function.Periodic.qParam w z.coe) - g.constantCoeff))
      (fundamentalStripFilter w) (𝓝 0) := by
  let l := fundamentalStripFilter w
  let c : ℝ := 2 * Real.pi / w
  have hc : 0 < c := div_pos (mul_pos (by norm_num) Real.pi_pos) hw
  have hop := nilpotentExponential_isBigO_fundamentalStrip (w := w) hN
  have hrem := g.toFun_sub_constantCoeff_isBigO hw hg
  have happly := continuousLinearMap_apply_isBigO hop hrem
  have hdecay : Tendsto (fun z : ℍ ↦ Real.exp (-c * z.im) * z.im ^ k) l (𝓝 0) :=
    tendsto_mul_of_isBigO_exp inf_le_left hc
      (Asymptotics.isBigO_refl (fun z : ℍ ↦ Real.exp (-c * z.im)) _)
      (Asymptotics.isBigO_refl (fun z : ℍ ↦ z.im ^ k) _)
  exact (happly.congr_right fun z ↦ by rw [mul_comm]).trans_tendsto hdecay

/-- If the constant Laurent coefficient lies in the nilpotent kernel, the logarithmic core tends
to that coefficient: the analytic remainder decays exponentially faster than the nilpotent
polynomial can grow. -/
theorem nilpotentExponential_toFun_tendsto_constantCoeff {w : ℝ} (hw : 0 < w)
    {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0) (g : VectorLaurentGerm V)
    (hg : g.HasNoNegativeCoefficients) (hker : N g.constantCoeff = 0) :
    Tendsto (fun z : ℍ ↦ nilpotentExponential N
      ((2 * Real.pi * Complex.I / w) * z.coe)
        (g.toFun (Function.Periodic.qParam w z.coe)))
      (fundamentalStripFilter w) (𝓝 g.constantCoeff) := by
  let l := fundamentalStripFilter w
  have hzero : Tendsto (fun z : ℍ ↦ nilpotentExponential N
      ((2 * Real.pi * Complex.I / w) * z.coe)
        (g.toFun (Function.Periodic.qParam w z.coe) - g.constantCoeff)) l (𝓝 0) :=
    nilpotentExponential_toFun_sub_constantCoeff_tendsto_zero hw hN g hg
  have hlim : Tendsto (fun z : ℍ ↦ nilpotentExponential N
      ((2 * Real.pi * Complex.I / w) * z.coe)
        (g.toFun (Function.Periodic.qParam w z.coe) - g.constantCoeff) + g.constantCoeff)
      l (𝓝 g.constantCoeff) := by
    simpa only [zero_add] using hzero.add_const g.constantCoeff
  refine hlim.congr fun z ↦ ?_
  calc
    nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)
          (g.toFun (Function.Periodic.qParam w z.coe) - g.constantCoeff) +
            g.constantCoeff =
        nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)
          (g.toFun (Function.Periodic.qParam w z.coe) - g.constantCoeff) +
            nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)
              g.constantCoeff := by rw [nilpotentExponential_apply_of_apply_eq_zero hN hker]
    _ = nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)
          ((g.toFun (Function.Periodic.qParam w z.coe) - g.constantCoeff) +
            g.constantCoeff) := (map_add _ _ _).symm
    _ = nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)
        (g.toFun (Function.Periodic.qParam w z.coe)) := by congr 2; abel

/-- Nilpotent exponentials at opposite parameters are two-sided inverses. -/
theorem nilpotentExponential_neg_mul_self (N : V →L[ℂ] V) (s : ℂ) :
    nilpotentExponential N (-s) * nilpotentExponential N s = 1 := by
  rw [nilpotentExponential, nilpotentExponential]
  have hcomm : Commute ((-s) • N) (s • N) := by
    rw [commute_iff_eq]
    simp
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm]
  · simp
  · simp [NormedSpace.expSeries_radius_eq_top]
  · simp [NormedSpace.expSeries_radius_eq_top]

/-- Nilpotent exponentials at opposite parameters are two-sided inverses. -/
theorem nilpotentExponential_mul_neg_self (N : V →L[ℂ] V) (s : ℂ) :
    nilpotentExponential N s * nilpotentExponential N (-s) = 1 := by
  simpa only [neg_neg] using nilpotentExponential_neg_mul_self N (-s)

/-- The actual vector-valued cusp block attached to a Laurent germ, a complex shift, and a
nilpotent logarithmic monodromy operator. -/
@[expose] noncomputable def logarithmicCuspBlock (w : ℝ) (r : ℂ) (N : V →L[ℂ] V)
    (g : VectorLaurentGerm V) (z : ℍ) : V :=
  Complex.exp (2 * Real.pi * Complex.I * r * z.coe / w) •
    nilpotentExponential N (2 * Real.pi * Complex.I * z.coe / w)
      (g.toFun (Function.Periodic.qParam w z.coe))

/-- The definition is the required scalar-shift times nilpotent-exponential factorization. -/
theorem logarithmicCuspBlock_factorization (w : ℝ) (r : ℂ) (N : V →L[ℂ] V)
    (g : VectorLaurentGerm V) (z : ℍ) :
    logarithmicCuspBlock w r N g z =
      Complex.exp (2 * Real.pi * Complex.I * r * z.coe / w) •
        nilpotentExponential N (2 * Real.pi * Complex.I * z.coe / w)
          (g.toFun (Function.Periodic.qParam w z.coe)) := rfl

/-- Applying the opposite scalar and nilpotent exponentials recovers the Laurent germ exactly. -/
theorem logarithmicCuspBlock_recover_germ (w : ℝ) (r : ℂ) (N : V →L[ℂ] V)
    (g : VectorLaurentGerm V) (z : ℍ) :
    nilpotentExponential N (-(2 * Real.pi * Complex.I * z.coe / w))
        (Complex.exp (-(2 * Real.pi * Complex.I * r * z.coe / w)) •
          logarithmicCuspBlock w r N g z) =
      g.toFun (Function.Periodic.qParam w z.coe) := by
  rw [logarithmicCuspBlock_factorization, map_smul, map_smul, smul_smul,
    ← Complex.exp_add]
  have hexp : -(2 * Real.pi * Complex.I * r * z.coe / w) +
      2 * Real.pi * Complex.I * r * z.coe / w = 0 := by ring
  rw [hexp, Complex.exp_zero, one_smul]
  change (nilpotentExponential N (-(2 * Real.pi * Complex.I * z.coe / w)) *
    nilpotentExponential N (2 * Real.pi * Complex.I * z.coe / w)) _ = _
  rw [nilpotentExponential_neg_mul_self]
  rfl

omit [CompleteSpace V] in
/-- The inverse nilpotent exponential has the same polynomial strip bound. -/
theorem nilpotentExponential_neg_isBigO_fundamentalStrip {w : ℝ} {N : V →L[ℂ] V}
    {k : ℕ} (hN : N ^ k = 0) :
    (fun z : ℍ ↦ nilpotentExponential N
      (-((2 * Real.pi * Complex.I / w) * z.coe))) =O[fundamentalStripFilter w]
        fun z ↦ z.im ^ k := by
  have hneg : (-N) ^ k = 0 := by
    rw [neg_pow, hN]
    simp
  simpa only [nilpotentExponential, neg_smul, smul_neg] using
    (nilpotentExponential_isBigO_fundamentalStrip (w := w) hneg)

omit [CompleteSpace V] in
/-- A nilpotent exponential orbit along a nontrivial real ray is bounded only when its initial
vector lies in the kernel of the generator. -/
theorem nilpotentExponential_apply_isBounded_atTop_iff {N : V →L[ℂ] V} {k : ℕ}
    (hN : N ^ k = 0) {a : V} {c : ℂ} (hc : c ≠ 0) :
    BoundedAtFilter atTop (fun x : ℝ ↦ nilpotentExponential N (c * x) a) ↔ N a = 0 := by
  constructor
  · intro hb
    by_contra hNa
    have hk : 1 < k := by
      by_contra hk
      interval_cases k
      · have hone : (1 : V →L[ℂ] V) = 0 := by simpa using hN
        have ha : a = 0 := by simpa using congrArg (fun f : V →L[ℂ] V ↦ f a) hone
        exact hNa (by simp [ha])
      · exact hNa (by simpa using congrArg (fun f : V →L[ℂ] V ↦ f a) hN)
    obtain ⟨φ, hφnorm, hφ⟩ := exists_dual_vector ℂ (N a) (norm_ne_zero_iff.mpr hNa)
    let P := nilpotentOrbitPolynomial φ N a c k
    have hcoeff : P.coeff 1 ≠ 0 := by
      dsimp [P]
      rw [nilpotentOrbitPolynomial, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single 1]
      · simp [hφ, hc, hNa]
      · intro j hj hj1
        simp [Ne.symm hj1]
      · simp [hk]
    have hdeg : 0 < P.degree := by
      rw [← not_le]
      intro hd
      have hP := Polynomial.eq_C_of_degree_le_zero hd
      have : P.coeff 1 = 0 := by rw [hP]; simp
      exact hcoeff this
    have hφb : (fun x : ℝ ↦ φ (nilpotentExponential N (c * x) a)) =O[atTop]
        fun _ ↦ (1 : ℝ) := by
      exact (φ.isBigO_comp _ _).trans hb
    have hPb : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) := by
      obtain ⟨C, hC⟩ := hφb.isBigOWith
      rw [Asymptotics.isBigOWith_iff] at hC
      refine isBoundedUnder_of_eventually_le (a := C) ?_
      filter_upwards [hC] with x hx
      dsimp [P]
      rw [nilpotentOrbitPolynomial_eval hN]
      simpa using hx
    have hz : Tendsto (fun x : ℝ ↦ ‖(x : ℂ)‖) atTop atTop := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using tendsto_abs_atTop_atTop
    exact (not_isBoundedUnder_of_tendsto_atTop
      (P.tendsto_norm_atTop hdeg hz)) hPb
  · intro ha
    have hconst : (fun x : ℝ ↦ nilpotentExponential N (c * x) a) = fun _ ↦ a := by
      funext x
      exact nilpotentExponential_apply_of_apply_eq_zero hN ha _
    rw [hconst]
    exact (tendsto_const_nhds.isBigO_one ℝ)

omit [CompleteSpace V] in
/-- A nonzero vector multiplied by a pure oscillatory phase can have a limit at positive
infinity only when the frequency is zero. -/
theorem oscillatory_smul_tendsto_imp_frequency_eq_zero {b : ℝ} {a : V} (ha : a ≠ 0)
    {L : V} (h : Tendsto (fun x : ℝ ↦ Complex.exp (Complex.I * (b * x)) • a)
      atTop (nhds L)) : b = 0 := by
  by_contra hb
  let T : ℝ := Real.pi / b
  have hT : Tendsto (fun x : ℝ ↦ x + T) atTop atTop :=
    tendsto_atTop_add_const_right atTop T tendsto_id
  have hshift := h.comp hT
  have hphase : ∀ x : ℝ,
      Complex.exp (Complex.I * (b * (x + T))) =
        -Complex.exp (Complex.I * (b * x)) := by
    intro x
    rw [show Complex.I * (b * (x + T)) =
        Complex.I * (b * x) + Real.pi * Complex.I by
      dsimp [T]
      push_cast
      field_simp]
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hneg : Tendsto (fun x : ℝ ↦ -(Complex.exp (Complex.I * (b * x)) • a))
      atTop (nhds L) := by
    refine hshift.congr fun x ↦ ?_
    simp only [Function.comp_apply]
    push_cast
    rw [hphase]
    simp
  have hLneg : Tendsto (fun x : ℝ ↦ -(Complex.exp (Complex.I * (b * x)) • a))
      atTop (nhds (-L)) := h.neg
  have hL : L = -L := tendsto_nhds_unique hneg hLneg
  have hLzero : L = 0 := by
    rw [eq_neg_iff_add_eq_zero] at hL
    have htwo : (2 : ℂ) • L = 0 := by simpa [two_smul ℂ L] using hL
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hnorm : Tendsto (fun _ : ℝ ↦ ‖a‖) atTop (nhds ‖L‖) := by
    refine h.norm.congr fun x ↦ ?_
    rw [norm_smul, Complex.norm_exp]
    simp
  have : ‖a‖ = ‖L‖ := tendsto_nhds_unique tendsto_const_nhds hnorm
  exact ha (norm_eq_zero.mp (by simpa [hLzero] using this))

/-- Below the next integral scalar exponent, boundedness forces the canonical Laurent germ to
have no pole.  The proof applies the explicit inverse scalar and nilpotent factors, then compares
the recovered germ with its nonzero leading Laurent coefficient. -/
theorem logarithmicCuspBlock_hasNoNegativeCoefficients_of_isBounded {w : ℝ} (hw : 0 < w)
    {r : ℂ} (hr : r.re < 1) {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    (g : VectorLaurentGerm V)
    (hF : IsBoundedOnFundamentalStrip w (logarithmicCuspBlock w r N g)) :
    g.HasNoNegativeCoefficients := by
  rw [VectorLaurentGerm.HasNoNegativeCoefficients]
  by_contra hpole
  let l := fundamentalStripFilter w
  have hbounded : (logarithmicCuspBlock w r N g) =O[l] fun _ ↦ (1 : ℝ) := by
    change BoundedAtFilter l (logarithmicCuspBlock w r N g) at hF
    exact hF
  have hscaled := (cuspScalarShift_isBigO hw (-r)).smul hbounded
  have hinv := nilpotentExponential_neg_isBigO_fundamentalStrip (w := w) hN
  have hrecover := continuousLinearMap_apply_isBigO hinv hscaled
  have hgrowth0 :
      (fun z : ℍ ↦ g.toFun (Function.Periodic.qParam w z.coe)) =O[l]
        fun z ↦ z.im ^ k * Real.exp (-(2 * Real.pi * (-r).re / w) * z.im) • 1 := by
    refine hrecover.congr_left fun z ↦ ?_
    rw [show -(2 * Real.pi * Complex.I / w * z.coe) =
        -(2 * Real.pi * Complex.I * z.coe / w) by ring,
      show 2 * Real.pi * Complex.I * -r * z.coe / w =
        -(2 * Real.pi * Complex.I * r * z.coe / w) by ring,
      logarithmicCuspBlock_recover_germ]
  have hgrowth :
      (fun z : ℍ ↦ g.toFun (Function.Periodic.qParam w z.coe)) =O[l]
        fun z ↦ z.im ^ k * Real.exp ((2 * Real.pi * r.re / w) * z.im) := by
    refine hgrowth0.congr_right fun z ↦ ?_
    rw [smul_eq_mul, mul_one]
    congr 1
    simp only [Complex.neg_re]
    ring_nf
  have hnum := (qParam_pow_isBigO (w := w) g.poleOrder).smul hgrowth
  have hnum' :
      (fun z : ℍ ↦ g.numerator (Function.Periodic.qParam w z.coe)) =O[l]
        fun z ↦ Real.exp (-(2 * Real.pi * (g.poleOrder - r.re) / w) * z.im) *
          z.im ^ k := by
    refine hnum.congr ?_ ?_
    · intro z
      simp only [VectorLaurentGerm.toFun, smul_smul]
      have hq : Function.Periodic.qParam w z.coe ≠ 0 := Complex.exp_ne_zero _
      rw [← mul_pow]
      rw [mul_inv_cancel₀ hq, one_pow, one_smul]
    · intro z
      simp only [smul_eq_mul]
      calc
        Real.exp (-(2 * Real.pi * g.poleOrder / w) * z.im) *
            (z.im ^ k * Real.exp (2 * Real.pi * r.re / w * z.im)) =
          (Real.exp (-(2 * Real.pi * g.poleOrder / w) * z.im) *
            Real.exp (2 * Real.pi * r.re / w * z.im)) * z.im ^ k := by ring
        _ = Real.exp (-(2 * Real.pi * g.poleOrder / w) * z.im +
            2 * Real.pi * r.re / w * z.im) * z.im ^ k := by rw [Real.exp_add]
        _ = Real.exp (-(2 * Real.pi * (g.poleOrder - r.re) / w) *
            z.im) * z.im ^ k := by congr 2; ring
  have hpolepos : 0 < g.poleOrder := Nat.pos_of_ne_zero hpole
  have hrate : 0 < 2 * Real.pi * (g.poleOrder - r.re) / w := by
    have : r.re < g.poleOrder := lt_of_lt_of_le hr (by exact_mod_cast hpolepos)
    positivity
  have hzero : Tendsto (fun z : ℍ ↦ g.numerator (Function.Periodic.qParam w z.coe)) l
      (𝓝 0) :=
    hnum'.trans_tendsto (tendsto_mul_of_isBigO_exp inf_le_left hrate
      (Asymptotics.isBigO_refl _ _) (Asymptotics.isBigO_refl _ _))
  have hlead : Tendsto (fun z : ℍ ↦ g.numerator (Function.Periodic.qParam w z.coe)) l
      (𝓝 (g.numerator 0)) :=
    g.hasFPowerSeries.continuousAt.tendsto.comp
      (((tendsto_qParam_atImInfty hw).mono_left inf_le_left).mono_right
        nhdsWithin_le_nhds)
  let _ : (fundamentalStripFilter w).NeBot := fundamentalStripFilter_neBot hw
  exact g.leadingCoeff_ne_zero hpole (tendsto_nhds_unique hlead hzero)

/-- At real-part-zero shift, boundedness forces the constant Laurent coefficient into the
nilpotent kernel. -/
theorem logarithmicCuspBlock_constantCoeff_mem_ker_of_isBounded {w : ℝ} (hw : 0 < w)
    {r : ℂ} (hr : r.re = 0) {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    (g : VectorLaurentGerm V)
    (hF : IsBoundedOnFundamentalStrip w (logarithmicCuspBlock w r N g)) :
    N g.constantCoeff = 0 := by
  let l := fundamentalStripFilter w
  have hg : g.HasNoNegativeCoefficients :=
    logarithmicCuspBlock_hasNoNegativeCoefficients_of_isBounded hw (by rw [hr]; norm_num)
      hN g hF
  have hF' : (logarithmicCuspBlock w r N g) =O[l] fun _ ↦ (1 : ℝ) := by
    change BoundedAtFilter l (logarithmicCuspBlock w r N g) at hF
    exact hF
  have hcore0 := (cuspScalarShift_isBigO hw (-r)).smul hF'
  have hcore1 :
      (fun z : ℍ ↦ nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)
        (g.toFun (Function.Periodic.qParam w z.coe))) =O[l]
          fun z ↦ Real.exp (-(2 * Real.pi * (-r).re / w) * z.im) • (1 : ℝ) := by
    refine hcore0.congr_left fun z ↦ ?_
    rw [logarithmicCuspBlock_factorization, smul_smul, ← Complex.exp_add]
    have : 2 * Real.pi * Complex.I * -r * z.coe / w +
        2 * Real.pi * Complex.I * r * z.coe / w = 0 := by ring
    rw [this, Complex.exp_zero, one_smul]
    congr 2
    ring
  have hcore :
      (fun z : ℍ ↦ nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)
        (g.toFun (Function.Periodic.qParam w z.coe))) =O[l] fun _ ↦ (1 : ℝ) := by
    simpa [hr] using hcore1
  have hrem := (nilpotentExponential_toFun_sub_constantCoeff_tendsto_zero hw hN g hg).isBigO_one ℝ
  have horbit0 := hcore.sub hrem
  have horbit :
      (fun z : ℍ ↦ nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)
        g.constantCoeff) =O[l] fun _ ↦ (1 : ℝ) := by
    refine horbit0.congr_left fun z ↦ ?_
    rw [← map_sub]
    congr 2
    abel
  have hseq := horbit.comp_tendsto (tendsto_verticalRay_fundamentalStrip hw)
  have hlinear :
      (fun x : ℝ ↦ nilpotentExponential N ((-(2 * Real.pi / w) : ℂ) * x)
        g.constantCoeff) =O[atTop] fun _ ↦ (1 : ℝ) := by
    refine hseq.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hs : (2 * Real.pi * Complex.I / w) * (verticalRay x).coe =
        (-(2 * Real.pi / w) : ℂ) * x := by
      apply Complex.ext <;>
        simp [verticalRay, max_eq_left hx, div_eq_mul_inv]
    change nilpotentExponential N ((2 * Real.pi * Complex.I / w) * (verticalRay x).coe)
      g.constantCoeff = _
    rw [hs]
  have hc : (-(2 * Real.pi / w) : ℂ) ≠ 0 := by
    exact_mod_cast (neg_ne_zero.mpr
      (div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hw.ne'))
  apply (nilpotentExponential_apply_isBounded_atTop_iff hN hc).mp
  exact hlinear

/-- On the real-part-zero boundary, convergence of the actual cusp block to zero forces its
constant Laurent coefficient to vanish. -/
theorem logarithmicCuspBlock_constantCoeff_eq_zero_of_tendsto_zero {w : ℝ} (hw : 0 < w)
    {r : ℂ} (hr : r.re = 0) {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    (g : VectorLaurentGerm V)
    (hF : TendstoOnFundamentalStrip w (logarithmicCuspBlock w r N g) 0) :
    g.constantCoeff = 0 := by
  have hbounded := hF.isBounded
  have hg := logarithmicCuspBlock_hasNoNegativeCoefficients_of_isBounded hw (by rw [hr]; norm_num)
    hN g hbounded
  have hker := logarithmicCuspBlock_constantCoeff_mem_ker_of_isBounded hw hr hN g hbounded
  have hcore := (nilpotentExponential_toFun_tendsto_constantCoeff hw hN g hg hker).comp
    (tendsto_verticalRay_fundamentalStrip hw)
  have hnorm : Tendsto (fun x : ℝ ↦ ‖logarithmicCuspBlock w r N g (verticalRay x)‖)
      atTop (𝓝 ‖g.constantCoeff‖) := by
    refine hcore.norm.congr fun x ↦ ?_
    rw [logarithmicCuspBlock_factorization, norm_smul, norm_cuspScalarShift]
    simp [verticalRay, hr]
    congr 3
    ring
  have hzero : Tendsto (fun x : ℝ ↦ ‖logarithmicCuspBlock w r N g (verticalRay x)‖)
      atTop (𝓝 0) := by
    simpa using (hF.comp (tendsto_verticalRay_fundamentalStrip hw)).norm
  exact norm_eq_zero.mp (tendsto_nhds_unique hnorm hzero)

/-- A logarithmic cusp block with positive real shift and no Laurent pole tends uniformly to zero
on the fundamental strip. -/
theorem logarithmicCuspBlock_tendsto_zero_of_re_pos {w : ℝ} (hw : 0 < w) {r : ℂ}
    (hr : 0 < r.re) {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    (g : VectorLaurentGerm V) (hg : g.HasNoNegativeCoefficients) :
    TendstoOnFundamentalStrip w (logarithmicCuspBlock w r N g) 0 := by
  change Tendsto (logarithmicCuspBlock w r N g) (fundamentalStripFilter w) (𝓝 0)
  let l := fundamentalStripFilter w
  let c : ℝ := 2 * Real.pi * r.re / w
  have hc : 0 < c := div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hr) hw
  have hg' : Tendsto (fun z : ℍ ↦ g.toFun (Function.Periodic.qParam w z.coe)) l
      (𝓝 g.constantCoeff) := g.tendsto_onFundamentalStrip hw hg
  have hnil := nilpotentExponential_apply_isBigO_fundamentalStrip hN hg'
  have hshift := cuspScalarShift_isBigO hw r
  have hblock :
      (fun z : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * r * z.coe / w) •
        nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)
          (g.toFun (Function.Periodic.qParam w z.coe))) =O[l]
        fun z ↦ Real.exp (-c * z.im) * z.im ^ k := by
    simpa only [smul_eq_mul] using hshift.smul hnil
  have hdecay : Tendsto (fun z : ℍ ↦ Real.exp (-c * z.im) * z.im ^ k) l (𝓝 0) :=
    tendsto_mul_of_isBigO_exp inf_le_left hc
      (Asymptotics.isBigO_refl (fun z : ℍ ↦ Real.exp (-c * z.im)) _)
      (Asymptotics.isBigO_refl (fun z : ℍ ↦ z.im ^ k) _)
  refine (hblock.trans_tendsto hdecay).congr fun z ↦ ?_
  rw [logarithmicCuspBlock_factorization]
  congr 2
  ring_nf

/-- With zero scalar shift, a no-pole logarithmic cusp block whose constant coefficient lies in
the nilpotent kernel tends to that coefficient. -/
theorem logarithmicCuspBlock_tendsto_constantCoeff_of_shift_eq_zero {w : ℝ} (hw : 0 < w)
    {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0) (g : VectorLaurentGerm V)
    (hg : g.HasNoNegativeCoefficients) (hker : N g.constantCoeff = 0) :
    TendstoOnFundamentalStrip w (logarithmicCuspBlock w 0 N g) g.constantCoeff := by
  change Tendsto (logarithmicCuspBlock w 0 N g) (fundamentalStripFilter w)
    (𝓝 g.constantCoeff)
  refine (nilpotentExponential_toFun_tendsto_constantCoeff hw hN g hg hker).congr fun z ↦ ?_
  simp [logarithmicCuspBlock]
  congr 2
  ring_nf

/-- On the real-part-zero boundary, a convergent block with nonzero constant coefficient has
zero scalar shift: a nontrivial pure phase cannot acquire a limit after the analytic remainder
has decayed. -/
theorem logarithmicCuspBlock_shift_eq_zero_of_tendsto_of_constantCoeff_ne_zero
    {w : ℝ} (hw : 0 < w) {r : ℂ} (hr : r.re = 0) {N : V →L[ℂ] V} {k : ℕ}
    (hN : N ^ k = 0) (g : VectorLaurentGerm V) (ha : g.constantCoeff ≠ 0)
    {L : V} (hF : TendstoOnFundamentalStrip w (logarithmicCuspBlock w r N g) L) :
    r = 0 := by
  let l := fundamentalStripFilter w
  have hbounded := hF.isBounded
  have hg := logarithmicCuspBlock_hasNoNegativeCoefficients_of_isBounded hw
    (by rw [hr]; norm_num) hN g hbounded
  have hker := logarithmicCuspBlock_constantCoeff_mem_ker_of_isBounded hw hr hN g hbounded
  have hcore := nilpotentExponential_toFun_tendsto_constantCoeff hw hN g hg hker
  have hcoreSub : Tendsto (fun z : ℍ ↦
      nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)
          (g.toFun (Function.Periodic.qParam w z.coe)) - g.constantCoeff)
      l (nhds 0) := by
    simpa only [sub_self] using hcore.sub_const g.constantCoeff
  have hphaseSub : Tendsto (fun z : ℍ ↦
      Complex.exp (2 * Real.pi * Complex.I * r * z.coe / w) •
        (nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)
          (g.toFun (Function.Periodic.qParam w z.coe)) - g.constantCoeff))
      l (nhds 0) := by
    apply (Asymptotics.isLittleO_one_iff ℝ).mp
    simpa [hr] using (cuspScalarShift_isBigO hw r).smul_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).mpr hcoreSub)
  have hphaseConst : Tendsto (fun z : ℍ ↦
      Complex.exp (2 * Real.pi * Complex.I * r * z.coe / w) • g.constantCoeff)
      l (nhds L) := by
    have hsub := hF.sub hphaseSub
    have hsub' : Tendsto (fun z : ℍ ↦ logarithmicCuspBlock w r N g z -
        Complex.exp (2 * Real.pi * Complex.I * r * z.coe / w) •
          (nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)
            (g.toFun (Function.Periodic.qParam w z.coe)) - g.constantCoeff))
        l (nhds L) := by simpa only [sub_zero] using hsub
    refine hsub'.congr fun z ↦ ?_
    rw [logarithmicCuspBlock_factorization, smul_sub]
    rw [show (2 * Real.pi * Complex.I / w) * z.coe =
      2 * Real.pi * Complex.I * z.coe / w by ring]
    abel
  let b : ℝ := -(2 * Real.pi * r.im / w)
  have hosc : Tendsto (fun x : ℝ ↦
      Complex.exp (Complex.I * (b * x)) • g.constantCoeff) atTop (nhds L) := by
    have hseq := hphaseConst.comp (tendsto_verticalRay_fundamentalStrip hw)
    refine hseq.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simp only [Function.comp_apply]
    congr 1
    apply congrArg Complex.exp
    apply Complex.ext
    · simp [b, verticalRay, max_eq_left hx, hr, div_eq_mul_inv]
    · simp [b, verticalRay, max_eq_left hx, hr, div_eq_mul_inv]
      ring
  have hb : b = 0 := oscillatory_smul_tendsto_imp_frequency_eq_zero ha hosc
  have him : r.im = 0 := by
    dsimp [b] at hb
    have hc : 2 * Real.pi / w ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hw.ne'
    apply (mul_eq_zero.mp ?_).resolve_left hc
    have hb' := neg_eq_zero.mp hb
    convert hb' using 1
    ring
  apply Complex.ext
  · simp [hr]
  · simp [him]

/-- On the real-part-zero boundary, a no-pole block with zero constant coefficient tends to zero;
the bounded oscillatory scalar cannot obstruct the exponentially decaying analytic remainder. -/
theorem logarithmicCuspBlock_tendsto_zero_of_re_eq_zero {w : ℝ} (hw : 0 < w) {r : ℂ}
    (hr : r.re = 0) {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    (g : VectorLaurentGerm V) (hg : g.HasNoNegativeCoefficients)
    (hzero : g.constantCoeff = 0) :
    TendstoOnFundamentalStrip w (logarithmicCuspBlock w r N g) 0 := by
  let l := fundamentalStripFilter w
  have hcore : Tendsto (fun z : ℍ ↦ nilpotentExponential N
      ((2 * Real.pi * Complex.I / w) * z.coe)
        (g.toFun (Function.Periodic.qParam w z.coe))) l (𝓝 0) := by
    simpa [hzero] using nilpotentExponential_toFun_tendsto_constantCoeff hw hN g hg
      (by simp [hzero])
  have hshift := cuspScalarShift_isBigO hw r
  have hproduct := hshift.smul_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).mpr hcore)
  have hlim : Tendsto (fun z : ℍ ↦
      Complex.exp (2 * Real.pi * Complex.I * r * z.coe / w) •
        nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)
          (g.toFun (Function.Periodic.qParam w z.coe))) l (𝓝 0) := by
    apply (Asymptotics.isLittleO_one_iff ℝ).mp
    simpa [hr] using hproduct
  change Tendsto (logarithmicCuspBlock w r N g) l (𝓝 0)
  refine hlim.congr fun z ↦ ?_
  rw [logarithmicCuspBlock_factorization]
  congr 2
  ring_nf

/-- Exact existence-of-limit criterion on the real-part-zero boundary.  Besides absence of a
Laurent pole and the nilpotent-kernel condition, either the scalar shift is actually zero or the
constant coefficient vanishes. -/
theorem logarithmicCuspBlock_exists_tendsto_iff_of_re_eq_zero {w : ℝ} (hw : 0 < w)
    {r : ℂ} (hr : r.re = 0) {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    (g : VectorLaurentGerm V) :
    (∃ L, TendstoOnFundamentalStrip w (logarithmicCuspBlock w r N g) L) ↔
      g.HasNoNegativeCoefficients ∧ N g.constantCoeff = 0 ∧
        (r = 0 ∨ g.constantCoeff = 0) := by
  constructor
  · rintro ⟨L, hF⟩
    have hbounded := hF.isBounded
    have hg := logarithmicCuspBlock_hasNoNegativeCoefficients_of_isBounded hw
      (by rw [hr]; norm_num) hN g hbounded
    have hker := logarithmicCuspBlock_constantCoeff_mem_ker_of_isBounded hw hr hN g hbounded
    refine ⟨hg, hker, ?_⟩
    by_cases ha : g.constantCoeff = 0
    · exact Or.inr ha
    · exact Or.inl
        (logarithmicCuspBlock_shift_eq_zero_of_tendsto_of_constantCoeff_ne_zero
          hw hr hN g ha hF)
  · rintro ⟨hg, hker, hrzero | hazero⟩
    · subst r
      exact ⟨g.constantCoeff,
        logarithmicCuspBlock_tendsto_constantCoeff_of_shift_eq_zero hw hN g hg hker⟩
    · exact ⟨0, logarithmicCuspBlock_tendsto_zero_of_re_eq_zero hw hr hN g hg hazero⟩

/-- On the real-part-zero boundary, the kernel condition on the constant coefficient suffices for
uniform boundedness on the fundamental strip. -/
theorem logarithmicCuspBlock_isBounded_of_re_eq_zero {w : ℝ} (hw : 0 < w) {r : ℂ}
    (hr : r.re = 0) {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    (g : VectorLaurentGerm V) (hg : g.HasNoNegativeCoefficients)
    (hker : N g.constantCoeff = 0) :
    IsBoundedOnFundamentalStrip w (logarithmicCuspBlock w r N g) := by
  let l := fundamentalStripFilter w
  have hcore := nilpotentExponential_toFun_tendsto_constantCoeff hw hN g hg hker
  have hproduct := (cuspScalarShift_isBigO hw r).smul (hcore.isBigO_one ℝ)
  change BoundedAtFilter l (logarithmicCuspBlock w r N g)
  rw [BoundedAtFilter]
  have hproduct' :
      (fun z : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * r * z.coe / w) •
        nilpotentExponential N ((2 * Real.pi * Complex.I / w) * z.coe)
          (g.toFun (Function.Periodic.qParam w z.coe))) =O[l] fun _ ↦ (1 : ℝ) := by
    simpa [hr] using hproduct
  refine hproduct'.congr_left fun z ↦ ?_
  rw [logarithmicCuspBlock_factorization]
  congr 2
  ring_nf

/-- For a nonnegative real shift and a no-pole germ, the usual kernel condition at real part zero
suffices for boundedness. -/
theorem logarithmicCuspBlock_isBounded {w : ℝ} (hw : 0 < w) {r : ℂ}
    (hr : 0 ≤ r.re) {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    (g : VectorLaurentGerm V) (hg : g.HasNoNegativeCoefficients)
    (hker : r.re = 0 → N g.constantCoeff = 0) :
    IsBoundedOnFundamentalStrip w (logarithmicCuspBlock w r N g) := by
  rcases hr.eq_or_lt with hre | hre
  · exact logarithmicCuspBlock_isBounded_of_re_eq_zero hw hre.symm hN g hg (hker hre.symm)
  · exact (logarithmicCuspBlock_tendsto_zero_of_re_pos hw hre hN g hg).isBounded

/-- Exact boundedness criterion below the next integral scalar exponent. -/
theorem logarithmicCuspBlock_isBounded_iff {w : ℝ} (hw : 0 < w) {r : ℂ}
    (hr0 : 0 ≤ r.re) (hr1 : r.re < 1) {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    (g : VectorLaurentGerm V) :
    IsBoundedOnFundamentalStrip w (logarithmicCuspBlock w r N g) ↔
      g.HasNoNegativeCoefficients ∧ (r.re = 0 → N g.constantCoeff = 0) := by
  constructor
  · intro hF
    exact ⟨logarithmicCuspBlock_hasNoNegativeCoefficients_of_isBounded hw hr1 hN g hF,
      fun hr ↦ logarithmicCuspBlock_constantCoeff_mem_ker_of_isBounded hw hr hN g hF⟩
  · rintro ⟨hg, hker⟩
    exact logarithmicCuspBlock_isBounded hw hr0 hN g hg hker

/-- For a nonnegative real shift and a no-pole germ, vanishing of the constant coefficient on the
real-part-zero boundary suffices for uniform convergence to zero. -/
theorem logarithmicCuspBlock_tendsto_zero {w : ℝ} (hw : 0 < w) {r : ℂ}
    (hr : 0 ≤ r.re) {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    (g : VectorLaurentGerm V) (hg : g.HasNoNegativeCoefficients)
    (hzero : r.re = 0 → g.constantCoeff = 0) :
    TendstoOnFundamentalStrip w (logarithmicCuspBlock w r N g) 0 := by
  rcases hr.eq_or_lt with hre | hre
  · exact logarithmicCuspBlock_tendsto_zero_of_re_eq_zero hw hre.symm hN g hg (hzero hre.symm)
  · exact logarithmicCuspBlock_tendsto_zero_of_re_pos hw hre hN g hg

/-- Exact uniform-vanishing criterion below the next integral scalar exponent. -/
theorem logarithmicCuspBlock_tendsto_zero_iff {w : ℝ} (hw : 0 < w) {r : ℂ}
    (hr0 : 0 ≤ r.re) (hr1 : r.re < 1) {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    (g : VectorLaurentGerm V) :
    TendstoOnFundamentalStrip w (logarithmicCuspBlock w r N g) 0 ↔
      g.HasNoNegativeCoefficients ∧ (r.re = 0 → g.constantCoeff = 0) := by
  constructor
  · intro hF
    exact ⟨logarithmicCuspBlock_hasNoNegativeCoefficients_of_isBounded hw hr1 hN g hF.isBounded,
      fun hr ↦ logarithmicCuspBlock_constantCoeff_eq_zero_of_tendsto_zero hw hr hN g hF⟩
  · rintro ⟨hg, hzero⟩
    exact logarithmicCuspBlock_tendsto_zero hw hr0 hN g hg hzero

end CuspBlock

end TauCeti.UpperHalfPlane
