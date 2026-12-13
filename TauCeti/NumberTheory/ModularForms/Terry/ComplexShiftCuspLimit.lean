/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Order.Filter.ZeroAndBoundedAtFilter

/-!
# Complex shifts of Laurent germs at a cusp

This file isolates the local analytic calculation behind the boundary condition for a
vector-valued modular function.  If a meromorphic germ has leading term `a₀ * q ^ n₀`, then
multiplication by the complex shift `exp (2 * π * I * r * τ / h)` changes its exponential rate
from `n₀` to `n₀ + r`.  In particular, boundedness is controlled by the real part of this actual
complex exponent.  The zero germ is kept separate, since it has no finite leading exponent.
-/

open scoped Topology
open Filter Function Set Asymptotics
open Complex hiding exp

namespace TauCeti.UpperHalfPlane

public section

noncomputable section

/-- The standard closed period strip in the complex scaling coordinate. -/
def cuspPeriodStrip (h : ℝ) : Set ℂ :=
  {τ | 0 ≤ τ.re ∧ τ.re ≤ h}

/-- The filter of points whose imaginary part tends to infinity inside one closed period strip. -/
def atImInftyInStrip (h : ℝ) : Filter ℂ :=
  comap im atTop ⊓ 𝓟 (cuspPeriodStrip h)

/-- A meromorphic germ has exact Laurent leading exponent `n₀` and coefficient `a₀` if it is
locally `q ^ n₀` times an analytic unit taking the value `a₀` at zero. -/
def HasExactLaurentLeading (g : ℂ → ℂ) (n₀ : ℤ) (a₀ : ℂ) : Prop :=
  ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = a₀ ∧ a₀ ≠ 0 ∧
    g =ᶠ[𝓝 0] fun q ↦ q ^ n₀ * u q

/-- The shifted pullback of a germ by the width-`h` cusp coordinate. -/
def complexShiftCuspPullback (h : ℝ) (r : ℂ) (g : ℂ → ℂ) (τ : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * I * r * τ / h) * g (Periodic.qParam h τ)

/-- Exact Laurent leading data already supplies Mathlib's meromorphic normal form. -/
theorem HasExactLaurentLeading.meromorphicNFAt {g : ℂ → ℂ} {n₀ : ℤ} {a₀ : ℂ}
    (hg : HasExactLaurentLeading g n₀ a₀) : MeromorphicNFAt g 0 := by
  rcases hg with ⟨u, hu, hua₀, ha₀, hgu⟩
  right
  refine ⟨n₀, u, hu, ?_, ?_⟩
  · rwa [hua₀]
  · filter_upwards [hgu] with q hq
    simpa [smul_eq_mul] using hq

/-- In particular, an exact Laurent leading germ is meromorphic at zero. -/
theorem HasExactLaurentLeading.meromorphicAt {g : ℂ → ℂ} {n₀ : ℤ} {a₀ : ℂ}
    (hg : HasExactLaurentLeading g n₀ a₀) : MeromorphicAt g 0 :=
  hg.meromorphicNFAt.meromorphicAt

/-- The exponent appearing in exact leading data is the actual meromorphic order. -/
theorem HasExactLaurentLeading.meromorphicOrderAt_eq {g : ℂ → ℂ} {n₀ : ℤ} {a₀ : ℂ}
    (hg : HasExactLaurentLeading g n₀ a₀) : meromorphicOrderAt g 0 = n₀ := by
  have hmero := hg.meromorphicAt
  rcases hg with ⟨u, hu, hua₀, ha₀, hgu⟩
  apply (meromorphicOrderAt_eq_int_iff hmero).2
  refine ⟨u, hu, ?_, ?_⟩
  · rwa [hua₀]
  · filter_upwards [hgu.filter_mono nhdsWithin_le_nhds] with q hq
    simpa [smul_eq_mul] using hq

/-- The leading coefficient in exact Laurent data is genuinely nonzero. -/
theorem HasExactLaurentLeading.coeff_ne_zero {g : ℂ → ℂ} {n₀ : ℤ} {a₀ : ℂ}
    (hg : HasExactLaurentLeading g n₀ a₀) : a₀ ≠ 0 := by
  rcases hg with ⟨_, _, _, ha₀, _⟩
  exact ha₀

/-- The identically-zero germ gives the identically-zero shifted pullback, independently of the
shift.  It is therefore intentionally excluded from finite-leading-exponent statements. -/
@[simp] theorem complexShiftCuspPullback_zero (h : ℝ) (r : ℂ) :
    complexShiftCuspPullback h r 0 = 0 := by
  ext τ
  simp [complexShiftCuspPullback]

/-- The real exponent which controls decay after applying a complex cusp shift. -/
def shiftedLaurentRate (n₀ : ℤ) (r : ℂ) : ℝ :=
  ((n₀ : ℂ) + r).re

/-- The real exponent occurring in the norm of a shifted Laurent monomial. -/
def complexShiftRealExponent (h : ℝ) (s : ℂ) (τ : ℂ) : ℝ :=
  -2 * Real.pi * (s.re * τ.im + s.im * τ.re) / h

@[simp] theorem shiftedLaurentRate_def (n₀ : ℤ) (r : ℂ) :
    shiftedLaurentRate n₀ r = n₀ + r.re := by
  simp [shiftedLaurentRate]

/-- Norm of the exponential carrying the shifted Laurent exponent.  This formula retains both
parts of the complex shift: the real part controls height and the imaginary part controls the
horizontal coordinate on the period strip. -/
theorem norm_complexShiftMonomial (h : ℝ) (s τ : ℂ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * I * s * τ / h)‖ =
      Real.exp (-2 * Real.pi * (s.re * τ.im + s.im * τ.re) / h) := by
  simp only [Complex.norm_exp, div_ofReal_re, mul_re, re_ofNat, ofReal_re, im_ofNat,
    ofReal_im, mul_zero, sub_zero, I_re, mul_im, zero_mul, add_zero, I_im, mul_one,
    sub_self, zero_sub, neg_mul]
  ring_nf

/-- The imaginary axis goes to infinity inside the standard period strip.  It is the test path
used for the necessary directions of the cusp criteria. -/
theorem tendsto_I_mul_atTop_atImInftyInStrip {h : ℝ} (hh : 0 < h) :
    Tendsto (fun y : ℝ ↦ I * y) atTop (atImInftyInStrip h) := by
  apply tendsto_inf.2
  constructor
  · rw [tendsto_comap_iff]
    convert (tendsto_id : Tendsto (fun y : ℝ ↦ y) atTop atTop) using 1
    ext y
    simp
  · rw [tendsto_principal]
    exact .of_forall fun y ↦ by simp [cuspPeriodStrip, hh.le]

/-- The first explicit diverging-height sequence used at a purely imaginary boundary
exponent.  Its shifted exponential phase is `1`. -/
def cuspPhaseOneSequence (h : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  I * (h * (n : ℝ) / |s.im|)

/-- The interlaced diverging-height sequence whose shifted exponential phase is `-1`. -/
def cuspPhaseNegOneSequence (h : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  I * (h * ((n : ℝ) + 1 / 2) / |s.im|)

/-- The phase-one sequence really tends to infinity in the closed cusp strip. -/
theorem tendsto_cuspPhaseOneSequence {h : ℝ} (hh : 0 < h) {s : ℂ}
    (hs : s.im ≠ 0) :
    Tendsto (cuspPhaseOneSequence h s) atTop (atImInftyInStrip h) := by
  have habs : 0 < |s.im| := abs_pos.mpr hs
  have hy : Tendsto (fun n : ℕ ↦ h * (n : ℝ) / |s.im|) atTop atTop := by
    convert tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos hh habs) using 1
    ext n
    ring
  apply ((tendsto_I_mul_atTop_atImInftyInStrip hh).comp hy).congr'
  exact .of_forall fun n ↦ by
    simp [cuspPhaseOneSequence]

/-- The phase-negative-one sequence also really tends to infinity in the closed cusp strip. -/
theorem tendsto_cuspPhaseNegOneSequence {h : ℝ} (hh : 0 < h) {s : ℂ}
    (hs : s.im ≠ 0) :
    Tendsto (cuspPhaseNegOneSequence h s) atTop (atImInftyInStrip h) := by
  have habs : 0 < |s.im| := abs_pos.mpr hs
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hy : Tendsto (fun n : ℕ ↦ h * ((n : ℝ) + 1 / 2) / |s.im|) atTop atTop := by
    convert hn.const_mul_atTop (div_pos hh habs) using 1
    ext n
    ring
  apply ((tendsto_I_mul_atTop_atImInftyInStrip hh).comp hy).congr'
  exact .of_forall fun n ↦ by
    simp [cuspPhaseNegOneSequence]

/-- Along the first explicit sequence, a nonzero purely imaginary shifted exponent has
constant phase `1`. -/
theorem exp_cuspPhaseOneSequence {h : ℝ} (hh : 0 < h) {s : ℂ}
    (hsre : s.re = 0) (hsim : s.im ≠ 0) (n : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * I * s * cuspPhaseOneSequence h s n / h) = 1 := by
  have hsform : s = (s.im : ℂ) * I := by
    apply Complex.ext
    · simp [hsre]
    · simp
  rw [hsform]
  by_cases hspos : 0 < s.im
  · rw [show 2 * (Real.pi : ℂ) * I * ((s.im : ℂ) * I) *
        cuspPhaseOneSequence h ((s.im : ℂ) * I) n / h =
        -((n : ℂ) * (2 * (Real.pi : ℂ) * I)) by
      simp only [cuspPhaseOneSequence, mul_im, ofReal_re, I_im, ofReal_im, I_re,
        mul_one, mul_zero]
      rw [add_zero, abs_of_pos hspos]
      field_simp [ne_of_gt hh, ne_of_gt hspos]
      ring_nf
      rw [I_sq]
      push_cast
      ring]
    rw [Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
  · have hsneg : s.im < 0 := lt_of_le_of_ne (le_of_not_gt hspos) hsim
    rw [show 2 * (Real.pi : ℂ) * I * ((s.im : ℂ) * I) *
        cuspPhaseOneSequence h ((s.im : ℂ) * I) n / h =
        (n : ℂ) * (2 * (Real.pi : ℂ) * I) by
      simp only [cuspPhaseOneSequence, mul_im, ofReal_re, I_im, ofReal_im, I_re,
        mul_one, mul_zero]
      rw [add_zero, abs_of_neg hsneg]
      field_simp [ne_of_gt hh, ne_of_lt hsneg]
      ring_nf
      rw [I_sq]
      push_cast
      ring]
    exact Complex.exp_nat_mul_two_pi_mul_I n

/-- Along the interlaced explicit sequence, the same exponent has constant phase `-1`. -/
theorem exp_cuspPhaseNegOneSequence {h : ℝ} (hh : 0 < h) {s : ℂ}
    (hsre : s.re = 0) (hsim : s.im ≠ 0) (n : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * I * s * cuspPhaseNegOneSequence h s n / h) = -1 := by
  have hsform : s = (s.im : ℂ) * I := by
    apply Complex.ext
    · simp [hsre]
    · simp
  rw [hsform]
  by_cases hspos : 0 < s.im
  · rw [show 2 * (Real.pi : ℂ) * I * ((s.im : ℂ) * I) *
        cuspPhaseNegOneSequence h ((s.im : ℂ) * I) n / h =
        -((n : ℂ) * (2 * (Real.pi : ℂ) * I)) - (Real.pi : ℂ) * I by
      simp only [cuspPhaseNegOneSequence, mul_im, ofReal_re, I_im, ofReal_im, I_re,
        mul_one, mul_zero]
      rw [add_zero, abs_of_pos hspos]
      field_simp [ne_of_gt hh, ne_of_gt hspos]
      ring_nf
      rw [I_sq]
      push_cast
      ring]
    rw [Complex.exp_sub_pi_mul_I, Complex.exp_neg,
      Complex.exp_nat_mul_two_pi_mul_I, inv_one]
  · have hsneg : s.im < 0 := lt_of_le_of_ne (le_of_not_gt hspos) hsim
    rw [show 2 * (Real.pi : ℂ) * I * ((s.im : ℂ) * I) *
        cuspPhaseNegOneSequence h ((s.im : ℂ) * I) n / h =
        (n : ℂ) * (2 * (Real.pi : ℂ) * I) + (Real.pi : ℂ) * I by
      simp only [cuspPhaseNegOneSequence, mul_im, ofReal_re, I_im, ofReal_im, I_re,
        mul_one, mul_zero]
      rw [add_zero, abs_of_neg hsneg]
      field_simp [ne_of_gt hh, ne_of_lt hsneg]
      ring_nf
      rw [I_sq]
      push_cast
      ring]
    rw [Complex.exp_add_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I]

/-- The real exponent of a complex shifted monomial is bounded above on a period strip exactly
when its height coefficient is nonnegative. -/
theorem isBoundedUnder_complexShiftRealExponent_iff {h : ℝ} (hh : 0 < h) (s : ℂ) :
    IsBoundedUnder (· ≤ ·) (atImInftyInStrip h) (complexShiftRealExponent h s) ↔
      0 ≤ s.re := by
  constructor
  · intro hb
    by_contra hs
    have hsneg : s.re < 0 := lt_of_not_ge hs
    have hpath := tendsto_I_mul_atTop_atImInftyInStrip hh
    have hbpath := hpath.isBoundedUnder_comp hb
    have hc : 0 < -2 * Real.pi * s.re / h := by
      rw [show -2 * Real.pi * s.re = (2 * Real.pi) * (-s.re) by ring]
      exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (neg_pos.mpr hsneg)) hh
    have ht : Tendsto (complexShiftRealExponent h s ∘ fun y : ℝ ↦ I * y) atTop atTop := by
      convert (tendsto_id.const_mul_atTop hc) using 1
      ext y
      simp [complexShiftRealExponent]
      ring
    exact (Filter.not_isBoundedUnder_of_tendsto_atTop ht) hbpath
  · intro hs
    refine ⟨2 * Real.pi * |s.im|, show
      ∀ᶠ τ : ℂ in atImInftyInStrip h,
        complexShiftRealExponent h s τ ≤ 2 * Real.pi * |s.im| from ?_⟩
    have him : ∀ᶠ τ : ℂ in atImInftyInStrip h, 0 ≤ τ.im := by
      apply Filter.Eventually.filter_mono inf_le_left
      exact (tendsto_comap : Tendsto im (comap im atTop) atTop).eventually
        (eventually_ge_atTop 0)
    have hstrip : ∀ᶠ τ : ℂ in atImInftyInStrip h, τ ∈ cuspPeriodStrip h := by
      apply Filter.Eventually.filter_mono inf_le_right
      exact eventually_mem_principal _
    filter_upwards [him, hstrip] with τ hτim hτstrip
    rcases hτstrip with ⟨hτre0, hτreh⟩
    have hd₁ : -|s.im| * τ.re ≤ s.im * τ.re := by
      exact mul_le_mul_of_nonneg_right (neg_abs_le s.im) hτre0
    have hd₂ : -|s.im| * h ≤ -|s.im| * τ.re := by
      exact mul_le_mul_of_nonpos_left hτreh (neg_nonpos.mpr (abs_nonneg s.im))
    rw [complexShiftRealExponent, div_le_iff₀ hh]
    nlinarith [Real.pi_pos, mul_nonneg hs hτim]

/-- If the real part of the shifted exponent is positive, its logarithmic norm tends to
negative infinity uniformly on the closed period strip. -/
theorem tendsto_complexShiftRealExponent_atBot {h : ℝ} (hh : 0 < h) {s : ℂ}
    (hs : 0 < s.re) :
    Tendsto (complexShiftRealExponent h s) (atImInftyInStrip h) atBot := by
  rw [tendsto_atBot]
  intro b
  let c : ℝ := -2 * Real.pi * s.re / h
  let C : ℝ := 2 * Real.pi * |s.im|
  have hc : c < 0 := by
    apply div_neg_of_neg_of_pos _ hh
    rw [show -2 * Real.pi * s.re = -(2 * Real.pi * s.re) by ring]
    exact neg_neg_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hs)
  have him : ∀ᶠ τ : ℂ in atImInftyInStrip h, (b - C) / c ≤ τ.im := by
    apply Filter.Eventually.filter_mono inf_le_left
    exact (tendsto_comap : Tendsto im (comap im atTop) atTop).eventually
      (eventually_ge_atTop ((b - C) / c))
  have hstrip : ∀ᶠ τ : ℂ in atImInftyInStrip h, τ ∈ cuspPeriodStrip h := by
    apply Filter.Eventually.filter_mono inf_le_right
    exact eventually_mem_principal _
  filter_upwards [him, hstrip] with τ hτim hτstrip
  rcases hτstrip with ⟨hτre0, hτreh⟩
  have hmain : c * τ.im ≤ b - C := by
    rw [mul_comm]
    exact (div_le_iff_of_neg hc).mp hτim
  have hside : -2 * Real.pi * s.im * τ.re / h ≤ C := by
    rw [div_le_iff₀ hh]
    dsimp [C]
    have hd₁ : -|s.im| * τ.re ≤ s.im * τ.re :=
      mul_le_mul_of_nonneg_right (neg_abs_le s.im) hτre0
    have hd₂ : -|s.im| * h ≤ -|s.im| * τ.re :=
      mul_le_mul_of_nonpos_left hτreh (neg_nonpos.mpr (abs_nonneg s.im))
    nlinarith [Real.pi_pos, hd₂.trans hd₁]
  calc
    complexShiftRealExponent h s τ =
        c * τ.im + (-2 * Real.pi * s.im * τ.re / h) := by
          simp only [complexShiftRealExponent, c]
          ring
    _ ≤ (b - C) + C := add_le_add hmain hside
    _ = b := by ring

/-- A shifted exponential monomial tends to zero on the cusp strip when its actual real
exponent is strictly positive. -/
theorem tendsto_complexShiftMonomial_zero {h : ℝ} (hh : 0 < h) {s : ℂ}
    (hs : 0 < s.re) :
    Tendsto (fun τ : ℂ ↦ Complex.exp (2 * (Real.pi : ℂ) * I * s * τ / h))
      (atImInftyInStrip h) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hexp := Real.tendsto_exp_atBot.comp
    (tendsto_complexShiftRealExponent_atBot hh hs)
  have heq :
      (fun τ : ℂ ↦ ‖Complex.exp (2 * (Real.pi : ℂ) * I * s * τ / h)‖) =
        fun τ ↦ Real.exp (complexShiftRealExponent h s τ) := by
    funext τ
    rw [norm_complexShiftMonomial]
    rfl
  rw [heq]
  change Tendsto (Real.exp ∘ complexShiftRealExponent h s)
    (atImInftyInStrip h) (𝓝 0)
  exact hexp

/-- A shifted exponential monomial is bounded on a period strip exactly when the real part of
its exponent is nonnegative. -/
theorem boundedAtFilter_complexShiftMonomial_iff {h : ℝ} (hh : 0 < h) (s : ℂ) :
    BoundedAtFilter (atImInftyInStrip h)
      (fun τ : ℂ ↦ Complex.exp (2 * (Real.pi : ℂ) * I * s * τ / h)) ↔
      0 ≤ s.re := by
  rw [BoundedAtFilter, ← isBigO_norm_left]
  have heq :
      (fun τ : ℂ ↦ ‖Complex.exp (2 * (Real.pi : ℂ) * I * s * τ / h)‖) =
        fun τ ↦ Real.exp (complexShiftRealExponent h s τ) := by
    funext τ
    rw [norm_complexShiftMonomial]
    rfl
  rw [heq]
  change ((fun τ : ℂ ↦ Real.exp (complexShiftRealExponent h s τ)) =O[atImInftyInStrip h]
    (fun _ : ℂ ↦ (1 : ℝ))) ↔ 0 ≤ s.re
  rw [Real.isBigO_exp_comp_one, isBoundedUnder_complexShiftRealExponent_iff hh]

/-- Exact leading data reduces the shifted germ to one exponential with exponent `n₀ + r`,
times an analytic unit converging to the actual leading coefficient.  This is the source-level
bridge from a meromorphic Laurent germ to the cusp-boundary estimates. -/
theorem HasExactLaurentLeading.eventuallyEq_shiftedUnit {g : ℂ → ℂ} {n₀ : ℤ} {a₀ : ℂ}
    (hg : HasExactLaurentLeading g n₀ a₀) {h : ℝ} (hh : 0 < h) (r : ℂ) :
    ∃ u : ℂ → ℂ,
      AnalyticAt ℂ u 0 ∧ u 0 = a₀ ∧
      Tendsto (fun τ ↦ u (Periodic.qParam h τ)) (atImInftyInStrip h) (𝓝 a₀) ∧
      complexShiftCuspPullback h r g =ᶠ[atImInftyInStrip h]
        fun τ ↦ Complex.exp
          (2 * (Real.pi : ℂ) * I * ((n₀ : ℂ) + r) * τ / h) *
            u (Periodic.qParam h τ) := by
  rcases hg with ⟨u, hu, hua₀, _, hgu⟩
  have hq : Tendsto (Periodic.qParam h) (atImInftyInStrip h) (𝓝 0) :=
    ((Periodic.qParam_tendsto hh).mono_left inf_le_left).mono_right nhdsWithin_le_nhds
  refine ⟨u, hu, hua₀, hua₀ ▸ hu.continuousAt.tendsto.comp hq, ?_⟩
  filter_upwards [hq.eventually hgu] with τ hτ
  rw [complexShiftCuspPullback, hτ, Periodic.qParam, ← Complex.exp_intCast_mul,
    ← mul_assoc, ← Complex.exp_add]
  congr 1
  ring_nf

/-- **Exact boundedness criterion.** A nonzero shifted Laurent germ is bounded at the cusp on a
closed period strip exactly when the real part of its actual exponent `n₀ + r` is nonnegative. -/
theorem HasExactLaurentLeading.boundedAtFilter_complexShiftCuspPullback_iff
    {g : ℂ → ℂ} {n₀ : ℤ} {a₀ : ℂ} (hg : HasExactLaurentLeading g n₀ a₀)
    {h : ℝ} (hh : 0 < h) (r : ℂ) :
    BoundedAtFilter (atImInftyInStrip h) (complexShiftCuspPullback h r g) ↔
      0 ≤ shiftedLaurentRate n₀ r := by
  rcases hg.eventuallyEq_shiftedUnit hh r with ⟨u, hu, hua₀, _, heq⟩
  have hu0 : u 0 ≠ 0 := by simpa [hua₀] using hg.coeff_ne_zero
  have hq : Tendsto (Periodic.qParam h) (atImInftyInStrip h) (𝓝 0) :=
    ((Periodic.qParam_tendsto hh).mono_left inf_le_left).mono_right nhdsWithin_le_nhds
  have hunit : (fun τ ↦ u (Periodic.qParam h τ)) =Θ[atImInftyInStrip h]
      (fun _ : ℂ ↦ (1 : ℂ)) :=
    (hu.continuousAt.isTheta hu0).comp_tendsto hq
  let m : ℂ → ℂ := fun τ ↦
    Complex.exp (2 * (Real.pi : ℂ) * I * ((n₀ : ℂ) + r) * τ / h)
  have hm : (fun τ ↦ m τ * u (Periodic.qParam h τ)) =Θ[atImInftyInStrip h] m := by
    simpa [m] using (isTheta_refl m (atImInftyInStrip h)).mul hunit
  have hf : complexShiftCuspPullback h r g =Θ[atImInftyInStrip h] m :=
    (Filter.EventuallyEq.isTheta heq).trans hm
  rw [BoundedAtFilter, hf.isBigO_congr_left]
  have hb := boundedAtFilter_complexShiftMonomial_iff hh ((n₀ : ℂ) + r)
  rw [BoundedAtFilter] at hb
  simpa [m, shiftedLaurentRate] using hb

/-- A nonzero exact Laurent leading term whose actual exponent lies on the real boundary cannot
tend to zero.  The imaginary-axis path already detects its nonzero limiting norm. -/
theorem HasExactLaurentLeading.not_tendsto_complexShiftCuspPullback_zero_of_rate_eq_zero
    {g : ℂ → ℂ} {n₀ : ℤ} {a₀ : ℂ} (hg : HasExactLaurentLeading g n₀ a₀)
    {h : ℝ} (hh : 0 < h) (r : ℂ) (hrate : shiftedLaurentRate n₀ r = 0) :
    ¬Tendsto (complexShiftCuspPullback h r g) (atImInftyInStrip h) (𝓝 0) := by
  let s : ℂ := (n₀ : ℂ) + r
  rcases hg.eventuallyEq_shiftedUnit hh r with ⟨u, _, _, hut, heq⟩
  intro hf
  have hsre : s.re = 0 := by simpa [s, shiftedLaurentRate] using hrate
  have hpath := tendsto_I_mul_atTop_atImInftyInStrip hh
  have hright0 : Tendsto
      ((fun τ : ℂ ↦ Complex.exp
        (2 * (Real.pi : ℂ) * I * s * τ / h) * u (Periodic.qParam h τ)) ∘
          fun y : ℝ ↦ I * y) atTop (𝓝 0) :=
    (hf.comp hpath).congr' (heq.comp_tendsto hpath)
  have hunitNorm : Tendsto (fun y : ℝ ↦ ‖u (Periodic.qParam h (I * y))‖)
      atTop (𝓝 ‖a₀‖) := (hut.comp hpath).norm
  have hnormeq :
      (fun y : ℝ ↦ ‖Complex.exp
          (2 * (Real.pi : ℂ) * I * s * (I * y) / h) *
            u (Periodic.qParam h (I * y))‖) =
        fun y : ℝ ↦ ‖u (Periodic.qParam h (I * y))‖ := by
    funext y
    rw [norm_mul, norm_complexShiftMonomial]
    simp [hsre]
  have hrightNorm := hnormeq ▸ hunitNorm
  have hrightNorm0 : Tendsto
      (fun y : ℝ ↦ ‖Complex.exp
          (2 * (Real.pi : ℂ) * I * s * (I * y) / h) *
            u (Periodic.qParam h (I * y))‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, norm_zero] using hright0.norm
  exact hg.coeff_ne_zero (norm_eq_zero.mp (tendsto_nhds_unique hrightNorm hrightNorm0))

/-- **Exact vanishing criterion.** A nonzero shifted Laurent germ tends to zero at the cusp
exactly when the real part of its actual exponent `n₀ + r` is strictly positive. -/
theorem HasExactLaurentLeading.tendsto_complexShiftCuspPullback_zero_iff
    {g : ℂ → ℂ} {n₀ : ℤ} {a₀ : ℂ} (hg : HasExactLaurentLeading g n₀ a₀)
    {h : ℝ} (hh : 0 < h) (r : ℂ) :
    Tendsto (complexShiftCuspPullback h r g) (atImInftyInStrip h) (𝓝 0) ↔
      0 < shiftedLaurentRate n₀ r := by
  constructor
  · intro hf
    have hb : BoundedAtFilter (atImInftyInStrip h)
        (complexShiftCuspPullback h r g) := hf.isBigO_one ℝ
    have hsnonneg := (hg.boundedAtFilter_complexShiftCuspPullback_iff hh r).mp hb
    refine lt_of_le_of_ne hsnonneg (Ne.symm ?_)
    intro hzero
    exact hg.not_tendsto_complexShiftCuspPullback_zero_of_rate_eq_zero hh r hzero hf
  · intro hs
    let s : ℂ := (n₀ : ℂ) + r
    rcases hg.eventuallyEq_shiftedUnit hh r with ⟨u, _, _, hut, heq⟩
    have hs' : 0 < s.re := by simpa [s, shiftedLaurentRate] using hs
    have hm := tendsto_complexShiftMonomial_zero hh hs'
    have hrhs : Tendsto
        (fun τ : ℂ ↦ Complex.exp
          (2 * (Real.pi : ℂ) * I * s * τ / h) * u (Periodic.qParam h τ))
        (atImInftyInStrip h) (𝓝 0) := by
      simpa [s] using hm.mul hut
    exact hrhs.congr' heq.symm

/-- At actual exponent zero, the shifted germ tends to its genuine Laurent leading
coefficient. -/
theorem HasExactLaurentLeading.tendsto_complexShiftCuspPullback_of_exponent_eq_zero
    {g : ℂ → ℂ} {n₀ : ℤ} {a₀ : ℂ} (hg : HasExactLaurentLeading g n₀ a₀)
    {h : ℝ} (hh : 0 < h) (r : ℂ) (hs : (n₀ : ℂ) + r = 0) :
    Tendsto (complexShiftCuspPullback h r g) (atImInftyInStrip h) (𝓝 a₀) := by
  rcases hg.eventuallyEq_shiftedUnit hh r with ⟨u, _, _, hut, heq⟩
  have heq' : complexShiftCuspPullback h r g =ᶠ[atImInftyInStrip h]
      fun τ ↦ u (Periodic.qParam h τ) := by
    filter_upwards [heq] with τ hτ
    rw [hτ, hs]
    simp
  exact hut.congr' heq'.symm

/-- A nonzero purely imaginary actual exponent supplies two explicit diverging-height
subsequences, along which the shifted germ tends to opposite nonzero leading values. -/
theorem HasExactLaurentLeading.tendsto_boundary_phase_sequences
    {g : ℂ → ℂ} {n₀ : ℤ} {a₀ : ℂ} (hg : HasExactLaurentLeading g n₀ a₀)
    {h : ℝ} (hh : 0 < h) (r : ℂ) (hrate : shiftedLaurentRate n₀ r = 0)
    (hs : (n₀ : ℂ) + r ≠ 0) :
    let s : ℂ := (n₀ : ℂ) + r
    Tendsto (cuspPhaseOneSequence h s) atTop (atImInftyInStrip h) ∧
    Tendsto (cuspPhaseNegOneSequence h s) atTop (atImInftyInStrip h) ∧
    Tendsto (complexShiftCuspPullback h r g ∘ cuspPhaseOneSequence h s)
      atTop (𝓝 a₀) ∧
    Tendsto (complexShiftCuspPullback h r g ∘ cuspPhaseNegOneSequence h s)
      atTop (𝓝 (-a₀)) := by
  let s : ℂ := (n₀ : ℂ) + r
  have hsre : s.re = 0 := by simpa [s, shiftedLaurentRate] using hrate
  have hsim : s.im ≠ 0 := by
    intro hsim0
    apply hs
    apply Complex.ext <;> assumption
  have hp := tendsto_cuspPhaseOneSequence hh hsim
  have hm := tendsto_cuspPhaseNegOneSequence hh hsim
  rcases hg.eventuallyEq_shiftedUnit hh r with ⟨u, _, _, hut, heq⟩
  have hrightp : Tendsto
      (fun n ↦ Complex.exp
        (2 * (Real.pi : ℂ) * I * s * cuspPhaseOneSequence h s n / h) *
          u (Periodic.qParam h (cuspPhaseOneSequence h s n))) atTop (𝓝 a₀) := by
    convert (hut.comp hp) using 1
    ext n
    rw [exp_cuspPhaseOneSequence hh hsre hsim, one_mul]
    rfl
  have hrightm : Tendsto
      (fun n ↦ Complex.exp
        (2 * (Real.pi : ℂ) * I * s * cuspPhaseNegOneSequence h s n / h) *
          u (Periodic.qParam h (cuspPhaseNegOneSequence h s n))) atTop (𝓝 (-a₀)) := by
    convert (hut.comp hm).neg using 1
    ext n
    rw [exp_cuspPhaseNegOneSequence hh hsre hsim, neg_one_mul]
    rfl
  refine ⟨hp, hm, hrightp.congr' ?_, hrightm.congr' ?_⟩
  · filter_upwards [heq.comp_tendsto hp] with n hn
    simpa [Function.comp_apply, s] using hn.symm
  · filter_upwards [heq.comp_tendsto hm] with n hn
    simpa [Function.comp_apply, s] using hn.symm

/-- **Exact finite-limit boundary criterion.** On the boundary where the real part of the
actual exponent is zero, a finite cusp limit exists exactly when the entire complex exponent
is zero.  The reverse implication uses the two explicit diverging-height sequences above,
whose phases are respectively `1` and `-1`. -/
theorem HasExactLaurentLeading.exists_tendsto_complexShiftCuspPullback_iff
    {g : ℂ → ℂ} {n₀ : ℤ} {a₀ : ℂ} (hg : HasExactLaurentLeading g n₀ a₀)
    {h : ℝ} (hh : 0 < h) (r : ℂ) (hrate : shiftedLaurentRate n₀ r = 0) :
    (∃ L : ℂ, Tendsto (complexShiftCuspPullback h r g)
      (atImInftyInStrip h) (𝓝 L)) ↔ (n₀ : ℂ) + r = 0 := by
  constructor
  · rintro ⟨L, hf⟩
    by_contra hs
    rcases hg.tendsto_boundary_phase_sequences hh r hrate hs with
      ⟨hp, hm, hfpA, hfmA⟩
    have hLp : L = a₀ := tendsto_nhds_unique (hf.comp hp) hfpA
    have hLm : L = -a₀ := tendsto_nhds_unique (hf.comp hm) hfmA
    have ha : a₀ = -a₀ := hLp.symm.trans hLm
    apply hg.coeff_ne_zero
    have hadd : a₀ + a₀ = 0 := calc
      a₀ + a₀ = -a₀ + a₀ := congrArg (fun z : ℂ ↦ z + a₀) ha
      _ = 0 := neg_add_cancel a₀
    have htwo : (2 : ℂ) * a₀ = 0 := by simpa [two_mul] using hadd
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  · intro hs
    exact ⟨a₀, hg.tendsto_complexShiftCuspPullback_of_exponent_eq_zero hh r hs⟩

/-- The finite-coordinate shifted pullback, retaining an independent complex shift and actual
integer leading exponent in every coordinate. -/
def complexShiftCuspVector {ι : Type*} (h : ℝ) (r : ι → ℂ)
    (g : ι → ℂ → ℂ) (τ : ℂ) : ι → ℂ :=
  fun i ↦ complexShiftCuspPullback h (r i) (g i) τ

/-- A finite shifted vector is bounded exactly when every actual coordinate exponent has
nonnegative real part. -/
theorem boundedAtFilter_complexShiftCuspVector_iff {ι : Type*} [Fintype ι]
    {g : ι → ℂ → ℂ} {n₀ : ι → ℤ} {a₀ r : ι → ℂ}
    (hg : ∀ i, HasExactLaurentLeading (g i) (n₀ i) (a₀ i))
    {h : ℝ} (hh : 0 < h) :
    BoundedAtFilter (atImInftyInStrip h) (complexShiftCuspVector h r g) ↔
      ∀ i, 0 ≤ shiftedLaurentRate (n₀ i) (r i) := by
  rw [BoundedAtFilter, isBigO_pi]
  constructor
  · intro hb i
    apply ((hg i).boundedAtFilter_complexShiftCuspPullback_iff hh (r i)).mp
    simpa [BoundedAtFilter, complexShiftCuspVector] using hb i
  · intro hr i
    have hi := ((hg i).boundedAtFilter_complexShiftCuspPullback_iff hh (r i)).mpr (hr i)
    simpa [BoundedAtFilter, complexShiftCuspVector] using hi

/-- A finite shifted vector tends to zero exactly when every actual coordinate exponent has
strictly positive real part. -/
theorem tendsto_complexShiftCuspVector_zero_iff {ι : Type*}
    {g : ι → ℂ → ℂ} {n₀ : ι → ℤ} {a₀ r : ι → ℂ}
    (hg : ∀ i, HasExactLaurentLeading (g i) (n₀ i) (a₀ i))
    {h : ℝ} (hh : 0 < h) :
    Tendsto (complexShiftCuspVector h r g) (atImInftyInStrip h) (𝓝 0) ↔
      ∀ i, 0 < shiftedLaurentRate (n₀ i) (r i) := by
  rw [tendsto_pi_nhds]
  constructor
  · intro ht i
    apply ((hg i).tendsto_complexShiftCuspPullback_zero_iff hh (r i)).mp
    simpa [complexShiftCuspVector] using ht i
  · intro hr i
    have hi := ((hg i).tendsto_complexShiftCuspPullback_zero_iff hh (r i)).mpr (hr i)
    simpa [complexShiftCuspVector] using hi

/-- On the coordinatewise real boundary, a finite vector limit exists exactly when every
actual complex coordinate exponent is zero. -/
theorem exists_tendsto_complexShiftCuspVector_iff {ι : Type*}
    {g : ι → ℂ → ℂ} {n₀ : ι → ℤ} {a₀ r : ι → ℂ}
    (hg : ∀ i, HasExactLaurentLeading (g i) (n₀ i) (a₀ i))
    {h : ℝ} (hh : 0 < h)
    (hrate : ∀ i, shiftedLaurentRate (n₀ i) (r i) = 0) :
    (∃ L : ι → ℂ, Tendsto (complexShiftCuspVector h r g)
      (atImInftyInStrip h) (𝓝 L)) ↔
      ∀ i, (n₀ i : ℂ) + r i = 0 := by
  constructor
  · rintro ⟨L, hL⟩ i
    apply ((hg i).exists_tendsto_complexShiftCuspPullback_iff hh (r i) (hrate i)).mp
    refine ⟨L i, ?_⟩
    simpa [complexShiftCuspVector] using (tendsto_pi_nhds.mp hL i)
  · intro hs
    refine ⟨a₀, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
    simpa [complexShiftCuspVector] using
      (hg i).tendsto_complexShiftCuspPullback_of_exponent_eq_zero hh (r i) (hs i)

/-- Any finite vector boundary limit extracts the actual Laurent leading coefficient in every
coordinate; in particular it also forces every full complex exponent to be zero. -/
theorem complexShiftCuspVector_limit_eq_coeff {ι : Type*}
    {g : ι → ℂ → ℂ} {n₀ : ι → ℤ} {a₀ r L : ι → ℂ}
    (hg : ∀ i, HasExactLaurentLeading (g i) (n₀ i) (a₀ i))
    {h : ℝ} (hh : 0 < h)
    (hrate : ∀ i, shiftedLaurentRate (n₀ i) (r i) = 0)
    (hL : Tendsto (complexShiftCuspVector h r g) (atImInftyInStrip h) (𝓝 L)) :
    (∀ i, (n₀ i : ℂ) + r i = 0) ∧ L = a₀ := by
  let _ : NeBot (atImInftyInStrip h) :=
    (tendsto_I_mul_atTop_atImInftyInStrip hh).neBot
  have hs : ∀ i, (n₀ i : ℂ) + r i = 0 :=
    (exists_tendsto_complexShiftCuspVector_iff hg hh hrate).mp ⟨L, hL⟩
  refine ⟨hs, funext fun i ↦ ?_⟩
  have hLi : Tendsto (complexShiftCuspPullback h (r i) (g i))
      (atImInftyInStrip h) (𝓝 (L i)) := by
    simpa [complexShiftCuspVector] using (tendsto_pi_nhds.mp hL i)
  exact tendsto_nhds_unique hLi
    ((hg i).tendsto_complexShiftCuspPullback_of_exponent_eq_zero hh (r i) (hs i))

end

end

end TauCeti.UpperHalfPlane
