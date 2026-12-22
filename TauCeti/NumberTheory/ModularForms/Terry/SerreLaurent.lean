/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Shift
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2.QExpansion

/-!
# Shifted Laurent coefficients of the Serre derivative

This file proves the local analytic calculation used for a Serre derivative at a cusp.  A Laurent
tail with lower integer exponent `n₀` is written as an actual normally convergent sum of
exponentials on an open subset of the complex plane.  Mathlib's locally uniform differentiation
theorem differentiates that actual sum.  A separate normally convergent Cauchy product with the
native expansion of `E₂` justifies the product occurring in the Serre derivative.

The resulting coefficient formula is packaged independently of any automorphic carrier.  Its
support lemmas show that the old lower bound is retained and, for a real shift, that absence of
nonpositive or negative actual exponents is preserved.  In particular, the actual exponent zero
is treated separately rather than inferred from a limiting argument for complex exponents.
-/

@[expose] public noncomputable section

open Complex Filter Finset UpperHalfPlane PowerSeries
open scoped ArithmeticFunction.sigma BigOperators Manifold MatrixGroups Topology

namespace TauCeti.Terry

/-- The `j`-th term of a shifted Laurent tail with lower exponent `n₀`. -/
public def shiftedLaurentTerm (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  a (n₀ + j) * exp (2 * Real.pi * I * (((n₀ + j : ℤ) : ℂ) + r) / (h : ℂ) * z)

/-- A shifted Laurent mode at an arbitrary integer exponent. -/
public def shiftedLaurentMode (h : ℕ+) (r : ℂ) (a : ℤ → ℂ) (n : ℤ) (z : ℂ) : ℂ :=
  a n * exp (2 * Real.pi * I * (((n : ℂ) + r) / (h : ℂ)) * z)

/-- The tail indexing is the arbitrary shifted mode at `n₀ + j`. -/
theorem shiftedLaurentTerm_eq_mode (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ)
    (j : ℕ) (z : ℂ) :
    shiftedLaurentTerm h r n₀ a j z = shiftedLaurentMode h r a (n₀ + j) z := by
  simp only [shiftedLaurentTerm, shiftedLaurentMode]
  congr 2
  ring

/-- The actual analytic function represented by a shifted Laurent tail. -/
public def shiftedLaurentSum (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, shiftedLaurentTerm h r n₀ a j z

/-- The Laurent germ `∑ⱼ a (n₀ + j) q ^ (n₀ + j)` in the cusp coordinate `q`. -/
public def laurentGerm (n₀ : ℤ) (a : ℤ → ℂ) (q : ℂ) : ℂ :=
  ∑' j : ℕ, a (n₀ + j) * q ^ (n₀ + j : ℤ)

/-- Each shifted exponential is the complex shift times the corresponding integer Laurent mode. -/
theorem qParam_mul_laurentTerm (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (j : ℕ) (z : ℂ) :
    Function.Periodic.qParam (h : ℝ) (r * z) *
        (a (n₀ + j) * Function.Periodic.qParam (h : ℝ) z ^ (n₀ + j : ℤ)) =
      shiftedLaurentTerm h r n₀ a j z := by
  rw [TauCeti.Periodic.qParam_zpow]
  simp only [Function.Periodic.qParam, shiftedLaurentTerm]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The shifted sum is the complex-shift cusp pullback of the Laurent germ; no branch of a
fractional power of `q_h` is introduced. -/
theorem shiftedLaurentSum_eq_complexShiftCuspPullback (h : ℕ+) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) (z : ℂ) :
    shiftedLaurentSum h r n₀ a z =
      TauCeti.UpperHalfPlane.complexShiftCuspPullback (h : ℝ) r (laurentGerm n₀ a) z := by
  rw [shiftedLaurentSum, TauCeti.UpperHalfPlane.complexShiftCuspPullback_apply, laurentGerm,
    ← tsum_mul_left]
  exact tsum_congr fun j ↦ (qParam_mul_laurentTerm h r n₀ a j z).symm

/-- The shifted Laurent tail restricted to the upper half-plane. -/
public def shiftedLaurentFunction (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) : ℍ → ℂ :=
  fun τ ↦ shiftedLaurentSum h r n₀ a τ

/-- The derivative of the complex shift `qParam h (r * z)`. -/
theorem hasDerivAt_qParam_mul (h : ℕ+) (r z : ℂ) :
    HasDerivAt (fun w ↦ Function.Periodic.qParam (h : ℝ) (r * w))
      (2 * Real.pi * I * r / (h : ℂ) * Function.Periodic.qParam (h : ℝ) (r * z)) z := by
  convert (TauCeti.Periodic.hasDerivAt_qParam (h : ℝ) (r * z)).comp z
    (hasDerivAt_const_mul r) using 1
  · rfl
  · push_cast
    ring

/-- The complex-plane chain rule for the complex-shift cusp pullback. -/
theorem hasDerivAt_complexShiftCuspPullback (h : ℕ+) (r : ℂ) {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g (Function.Periodic.qParam (h : ℝ) z)) :
    HasDerivAt (TauCeti.UpperHalfPlane.complexShiftCuspPullback (h : ℝ) r g)
      (2 * Real.pi * I * Function.Periodic.qParam (h : ℝ) (r * z) *
        (r * g (Function.Periodic.qParam (h : ℝ) z) +
          Function.Periodic.qParam (h : ℝ) z *
            deriv g (Function.Periodic.qParam (h : ℝ) z)) / (h : ℂ)) z := by
  convert (hasDerivAt_qParam_mul h r z).mul
    (hg.hasDerivAt.comp z (TauCeti.Periodic.hasDerivAt_qParam (h : ℝ) z)) using 1
  · ext w
    simp only [TauCeti.UpperHalfPlane.complexShiftCuspPullback_apply, Pi.mul_apply,
      Function.comp_apply]
  · simp only [Function.comp_apply]
    push_cast
    ring

/-- Native normalized differentiation of the complex-shift cusp pullback on `ℍ`. -/
theorem normalizedDeriv_complexShiftCuspPullback (h : ℕ+) (r : ℂ) {g : ℂ → ℂ} (τ : ℍ)
    (hg : DifferentiableAt ℂ g (Function.Periodic.qParam (h : ℝ) τ)) :
    Derivative.normalizedDerivOfComplex
        (fun τ : ℍ ↦ TauCeti.UpperHalfPlane.complexShiftCuspPullback (h : ℝ) r g τ) τ =
      Function.Periodic.qParam (h : ℝ) (r * τ) *
        (r * g (Function.Periodic.qParam (h : ℝ) τ) +
          Function.Periodic.qParam (h : ℝ) τ *
            deriv g (Function.Periodic.qParam (h : ℝ) τ)) / (h : ℂ) := by
  have hcomp : ((fun τ : ℍ ↦ TauCeti.UpperHalfPlane.complexShiftCuspPullback (h : ℝ) r g τ) ∘
      UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        TauCeti.UpperHalfPlane.complexShiftCuspPullback (h : ℝ) r g :=
    (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex τ.im_pos).fun_comp _
  rw [Derivative.normalizedDerivOfComplex, hcomp.deriv_eq,
    (hasDerivAt_complexShiftCuspPullback h r hg).deriv]
  field_simp [Complex.I_ne_zero, Real.pi_ne_zero, show (h : ℂ) ≠ 0 by positivity]

/-- Removing the shift from the native Serre derivative gives the expected `r`-gauge formula. -/
theorem qParam_mul_serreDerivative_complexShiftCuspPullback (h : ℕ+) (k : ℤ) (r : ℂ)
    {g : ℂ → ℂ} (τ : ℍ)
    (hg : DifferentiableAt ℂ g (Function.Periodic.qParam (h : ℝ) τ)) :
    Function.Periodic.qParam (h : ℝ) (-r * τ) *
        Derivative.serreDerivative (k : ℂ)
          (fun τ : ℍ ↦ TauCeti.UpperHalfPlane.complexShiftCuspPullback (h : ℝ) r g τ) τ =
      (r * g (Function.Periodic.qParam (h : ℝ) τ) +
          Function.Periodic.qParam (h : ℝ) τ *
            deriv g (Function.Periodic.qParam (h : ℝ) τ)) / (h : ℂ) -
        (k : ℂ) / 12 * EisensteinSeries.E2 τ *
          g (Function.Periodic.qParam (h : ℝ) τ) := by
  have hshift : Function.Periodic.qParam (h : ℝ) (-r * τ) *
      Function.Periodic.qParam (h : ℝ) (r * τ) = 1 := by
    simp only [Function.Periodic.qParam, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  rw [Derivative.serreDerivative_apply, normalizedDeriv_complexShiftCuspPullback h r τ hg,
    TauCeti.UpperHalfPlane.complexShiftCuspPullback_apply]
  linear_combination
    ((r * g (Function.Periodic.qParam (h : ℝ) τ) +
          Function.Periodic.qParam (h : ℝ) τ *
            deriv g (Function.Periodic.qParam (h : ℝ) τ)) / (h : ℂ) -
        (k : ℂ) / 12 * EisensteinSeries.E2 τ *
          g (Function.Periodic.qParam (h : ℝ) τ)) * hshift

/-- The derivative of one shifted Laurent mode has its expected actual exponent. -/
theorem hasDerivAt_shiftedLaurentTerm (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ)
    (j : ℕ) (z : ℂ) :
    HasDerivAt (shiftedLaurentTerm h r n₀ a j)
      (2 * Real.pi * I * (((n₀ + j : ℤ) : ℂ) + r) / (h : ℂ) *
        shiftedLaurentTerm h r n₀ a j z) z := by
  convert (((Complex.hasDerivAt_exp _).comp z
      (hasDerivAt_const_mul
        (2 * Real.pi * I * (((n₀ + j : ℤ) : ℂ) + r) / (h : ℂ)))).const_mul
          (a (n₀ + j))) using 1
  · ext w
    simp only [shiftedLaurentTerm, Function.comp_apply]
  · simp only [shiftedLaurentTerm]
    ring

/-- A summable uniform majorant on an open set gives normal convergence and differentiability of
the actual shifted Laurent tail there. -/
theorem differentiableOn_shiftedLaurentSum_of_summable_norm (h : ℕ+) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) {U : Set ℂ} {u : ℕ → ℝ} (hu : Summable u) (hU : IsOpen U)
    (hmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm h r n₀ a j z‖ ≤ u j) :
    DifferentiableOn ℂ (shiftedLaurentSum h r n₀ a) U := by
  apply Complex.differentiableOn_tsum_of_summable_norm hu _ hU hmaj
  exact fun j z _ ↦
    (hasDerivAt_shiftedLaurentTerm h r n₀ a j z).differentiableAt.differentiableWithinAt

/-- Termwise differentiation of the actual normally convergent shifted Laurent tail. -/
theorem hasSum_deriv_shiftedLaurentTerm_of_summable_norm (h : ℕ+) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) {U : Set ℂ} {u : ℕ → ℝ} (hu : Summable u) (hU : IsOpen U)
    (hmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm h r n₀ a j z‖ ≤ u j) {z : ℂ}
    (hz : z ∈ U) :
    HasSum (fun (j : ℕ) ↦ 2 * Real.pi * I * (((n₀ + j : ℤ) : ℂ) + r) / (h : ℂ) *
      shiftedLaurentTerm h r n₀ a j z) (deriv (shiftedLaurentSum h r n₀ a) z) := by
  convert Complex.hasSum_deriv_of_summable_norm hu
    (fun j z _ ↦
      (hasDerivAt_shiftedLaurentTerm h r n₀ a j z).differentiableAt.differentiableWithinAt)
    hU hmaj hz using 1
  · ext j
    exact (hasDerivAt_shiftedLaurentTerm h r n₀ a j z).deriv.symm
  · rfl

/-- Normalized differentiation of the actual upper-half-plane function is the normally convergent
sum obtained by multiplying each coefficient by `(n + r) / h`. -/
theorem hasSum_normalizedDeriv_shiftedLaurentFunction (h : ℕ+) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) {U : Set ℂ} {u : ℕ → ℝ} (hu : Summable u) (hU : IsOpen U)
    (hmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm h r n₀ a j z‖ ≤ u j) (τ : ℍ)
    (hτ : (τ : ℂ) ∈ U) :
    HasSum (fun (j : ℕ) ↦ ((((n₀ + j : ℤ) : ℂ) + r) / (h : ℂ)) *
      shiftedLaurentTerm h r n₀ a j τ)
      (Derivative.normalizedDerivOfComplex (shiftedLaurentFunction h r n₀ a) τ) := by
  have hsum := hasSum_deriv_shiftedLaurentTerm_of_summable_norm h r n₀ a hu hU hmaj hτ
  have hcomp : (shiftedLaurentFunction h r n₀ a ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      shiftedLaurentSum h r n₀ a :=
    (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex τ.im_pos).fun_comp _
  rw [Derivative.normalizedDerivOfComplex, hcomp.deriv_eq]
  convert hsum.mul_left ((2 * Real.pi * I)⁻¹) using 1
  · funext j
    field_simp [Complex.I_ne_zero, Real.pi_ne_zero]

/-- A positive Fourier mode of `E₂`, multiplied by the shifted input mode at `n - hm`,
contributes exactly `2k σ₁(m) a(n-hm)` to the actual shifted exponential at output index `n`.
This is the termwise analytic reindexing behind the finite coefficient convolution. -/
theorem neg_weight_mul_formalE2_mul_shiftedLaurentMode (h : ℕ+) (k : ℤ) (r : ℂ)
    (a : ℤ → ℂ) (n : ℤ) (m : ℕ) (hm : m ≠ 0) (τ : ℍ) :
    -(k : ℂ) / 12 * (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
        shiftedLaurentMode h r a (n - (h : ℕ) * m) τ =
      2 * (k : ℂ) * (ArithmeticFunction.sigma 1 m : ℂ) *
        a (n - (h : ℕ) * m) *
          exp (2 * Real.pi * I * (((n : ℂ) + r) / (h : ℂ)) * τ) := by
  have hq : cexp (2 * Real.pi * I * τ) ^ m = exp (2 * Real.pi * I * (m : ℂ) * τ) := by
    rw [← Complex.exp_natCast_mul]
    ring_nf
  have hc : coeff m formalE2 = -24 * (ArithmeticFunction.sigma 1 m : ℂ) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    exact coeff_succ_formalE2 m'
  rw [hc, smul_eq_mul, hq]
  simp only [shiftedLaurentMode]
  rw [show
    -(k : ℂ) / 12 * ((-24 * ArithmeticFunction.sigma 1 m : ℂ) *
          exp (2 * Real.pi * I * (m : ℂ) * τ)) *
            (a (n - (h : ℕ) * m) *
              exp (2 * Real.pi * I *
                ((((n - (h : ℕ) * m : ℤ) : ℂ) + r) / (h : ℂ)) * τ)) =
        2 * (k : ℂ) * (ArithmeticFunction.sigma 1 m : ℂ) *
          a (n - (h : ℕ) * m) *
            (exp (2 * Real.pi * I * (m : ℂ) * τ) *
              exp (2 * Real.pi * I *
                ((((n - (h : ℕ) * m : ℤ) : ℂ) + r) / (h : ℂ)) * τ)) by ring]
  rw [← Complex.exp_add]
  congr 2
  field_simp [show (h : ℂ) ≠ 0 by positivity]
  push_cast
  ring

/-- After regrouping by output index `t`, a positive `E₂` mode in the finite fiber is exactly
the corresponding positive-mode summand of the shifted Serre coefficient at `n₀ + t`. -/
theorem neg_weight_mul_formalE2_mul_shiftedLaurentTerm_reindex (h : ℕ+) (k : ℤ) (r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) (t m : ℕ) (hm : m ≤ t / (h : ℕ)) (hm0 : m ≠ 0) (τ : ℍ) :
    -(k : ℂ) / 12 * (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
        shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ =
      2 * (k : ℂ) * (ArithmeticFunction.sigma 1 m : ℂ) *
        a (n₀ + (t : ℤ) - ((h : ℕ) * m : ℕ)) *
          exp (2 * Real.pi * I *
            (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / (h : ℂ)) * τ) := by
  have hmul : (h : ℕ) * m ≤ t := by
    have := (Nat.le_div_iff_mul_le (show 0 < (h : ℕ) by positivity)).1 hm
    simpa [Nat.mul_comm] using this
  have hindex : n₀ + ((t - (h : ℕ) * m : ℕ) : ℤ) =
      n₀ + (t : ℤ) - ((h : ℕ) * m : ℕ) := by
    omega
  rw [shiftedLaurentTerm_eq_mode, hindex]
  exact neg_weight_mul_formalE2_mul_shiftedLaurentMode h k r a (n₀ + t) m hm0 τ

/-- The product of the native `E₂` expansion and a shifted Laurent germ is an actual normally
convergent double series.  This is the analytic product step behind the coefficient convolution. -/
theorem hasSum_formalE2_mul_shiftedLaurentTerm (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ)
    (τ : ℍ) (hF : Summable fun j ↦ ‖shiftedLaurentTerm h r n₀ a j τ‖) :
    HasSum (fun p : ℕ × ℕ ↦ (coeff p.1 formalE2 • cexp (2 * Real.pi * I * τ) ^ p.1) *
        shiftedLaurentTerm h r n₀ a p.2 τ)
      (EisensteinSeries.E2 τ * shiftedLaurentSum h r n₀ a τ) :=
  (hasSum_formalE2 τ).mul hF.of_norm.hasSum
    (summable_mul_of_summable_norm (hasSum_formalE2 τ).summable.norm hF)

/-- The finite fiber of pairs satisfying `h * m + j = t`, parametrized by the possible
nonnegative `E₂` mode `m`. -/
private def widthFiberEquiv (h : ℕ+) (t : ℕ) :
    {p : ℕ × ℕ // (h : ℕ) * p.1 + p.2 = t} ≃ Fin (t / (h : ℕ) + 1) where
  toFun p := ⟨p.val.fst, by
    have hp : (h : ℕ) * p.val.fst + p.val.snd = t := p.property
    have hmul' : (h : ℕ) * p.val.fst ≤ t :=
      (Nat.le_add_right ((h : ℕ) * p.val.fst) p.val.snd).trans_eq hp
    have hmul : p.val.fst * (h : ℕ) ≤ t := by simpa [Nat.mul_comm] using hmul'
    have hm : p.val.fst ≤ t / (h : ℕ) :=
      (Nat.le_div_iff_mul_le (show 0 < (h : ℕ) by positivity)).2 hmul
    omega⟩
  invFun m := ⟨(m, t - (h : ℕ) * m), by
    have hm : m ≤ t / (h : ℕ) := by omega
    have hmul : m * (h : ℕ) ≤ t :=
      (Nat.le_div_iff_mul_le (show 0 < (h : ℕ) by positivity)).1 hm
    have hmul' : (h : ℕ) * m ≤ t := by simpa [Nat.mul_comm] using hmul
    exact Nat.add_sub_of_le hmul'⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hp : (h : ℕ) * p.val.fst + p.val.snd = t := p.property
      change t - (h : ℕ) * p.val.fst = p.val.snd
      calc
        t - (h : ℕ) * p.val.fst =
            ((h : ℕ) * p.val.fst + p.val.snd) - (h : ℕ) * p.val.fst := by rw [hp]
        _ = p.val.snd := Nat.add_sub_cancel_left _ _
  right_inv m := Fin.ext rfl

/-- Regroup the normally convergent `E₂`--Laurent product by its actual output exponent.
The `t`-th fiber is finite because its pairs satisfy `h * m + j = t`. -/
theorem hasSum_formalE2_mul_shiftedLaurentTerm_reindex (h : ℕ+) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) (τ : ℍ) (hF : Summable fun j ↦ ‖shiftedLaurentTerm h r n₀ a j τ‖) :
    HasSum
      (fun t : ℕ ↦ ∑ m : Fin (t / (h : ℕ) + 1),
        (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
          shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ)
      (EisensteinSeries.E2 τ * shiftedLaurentSum h r n₀ a τ) := by
  have hfiber := (hasSum_formalE2_mul_shiftedLaurentTerm h r n₀ a τ hF).tsum_fiberwise
    (fun p : ℕ × ℕ ↦ (h : ℕ) * p.1 + p.2)
  convert hfiber using 1
  ext t
  let e : {p : ℕ × ℕ // p ∈ (fun q ↦ (h : ℕ) * q.1 + q.2) ⁻¹' {t}} ≃
      Fin (t / (h : ℕ) + 1) :=
    (Set.equivOfEq (show
      (fun q : ℕ × ℕ ↦ (h : ℕ) * q.1 + q.2) ⁻¹' {t} =
        {p | (h : ℕ) * p.1 + p.2 = t} by
      ext p
      simp)).trans (widthFiberEquiv h t)
  calc
    (∑ m : Fin (t / (h : ℕ) + 1),
        (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
          shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ) =
      ∑' m : Fin (t / (h : ℕ) + 1),
        (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
          shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ := (tsum_fintype _).symm
    _ = _ := e.symm.tsum_eq fun p ↦
      (coeff p.val.1 formalE2 • cexp (2 * Real.pi * I * τ) ^ p.val.1) *
        shiftedLaurentTerm h r n₀ a p.val.2 τ

/-- The native Serre derivative of the actual shifted Laurent function is the difference of the
normally convergent differentiated series and the normally convergent `E₂` product series. -/
theorem serreDerivative_shiftedLaurentFunction_eq_tsum (h : ℕ+) (k : ℤ) (r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) {U : Set ℂ} {u : ℕ → ℝ} (hu : Summable u) (hU : IsOpen U)
    (hmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm h r n₀ a j z‖ ≤ u j) (τ : ℍ)
    (hτ : (τ : ℂ) ∈ U) :
    Derivative.serreDerivative (k : ℂ) (shiftedLaurentFunction h r n₀ a) τ =
      (∑' j : ℕ, ((((n₀ + j : ℤ) : ℂ) + r) / (h : ℂ)) *
        shiftedLaurentTerm h r n₀ a j τ) -
      (k : ℂ) / 12 * ∑' p : ℕ × ℕ,
        (coeff p.1 formalE2 • cexp (2 * Real.pi * I * τ) ^ p.1) *
          shiftedLaurentTerm h r n₀ a p.2 τ := by
  rw [Derivative.serreDerivative_apply,
    (hasSum_normalizedDeriv_shiftedLaurentFunction h r n₀ a hu hU hmaj τ hτ).tsum_eq,
    (hasSum_formalE2_mul_shiftedLaurentTerm h r n₀ a τ
      (hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ hmaj j τ hτ)).tsum_eq]
  simp only [shiftedLaurentFunction, shiftedLaurentSum]
  ring

/-- The meromorphic germ obtained after removing the shift from a Serre derivative. -/
public def serreGaugeGerm (h : ℕ+) (k : ℤ) (r : ℂ) (E g : ℂ → ℂ) (q : ℂ) : ℂ :=
  (q * deriv g q + r * g q) / (h : ℂ) - (k : ℂ) / 12 * E q * g q

/-- The analytic germ formula agrees pointwise with the gauge of the native Serre derivative
whenever `E` represents the native `E₂` function in the supplied cusp coordinate. -/
theorem qParam_mul_serreDerivative_eq_serreGaugeGerm (h : ℕ+) (k : ℤ) (r : ℂ)
    {E g : ℂ → ℂ} (τ : ℍ)
    (hg : DifferentiableAt ℂ g (Function.Periodic.qParam (h : ℝ) τ))
    (hE : E (Function.Periodic.qParam (h : ℝ) τ) = EisensteinSeries.E2 τ) :
    Function.Periodic.qParam (h : ℝ) (-r * τ) *
        Derivative.serreDerivative (k : ℂ)
          (fun τ : ℍ ↦ TauCeti.UpperHalfPlane.complexShiftCuspPullback (h : ℝ) r g τ) τ =
      serreGaugeGerm h k r E g (Function.Periodic.qParam (h : ℝ) τ) := by
  rw [qParam_mul_serreDerivative_complexShiftCuspPullback h k r τ hg]
  simp only [serreGaugeGerm, hE]
  ring

/-- A meromorphic Laurent germ stays meromorphic after the shifted Serre operation. -/
theorem meromorphicAt_serreGaugeGerm (h : ℕ+) (k : ℤ) (r : ℂ) {E g : ℂ → ℂ}
    (hE : AnalyticAt ℂ E 0) (hg : MeromorphicAt g 0) :
    MeromorphicAt (serreGaugeGerm h k r E g) 0 := by
  unfold serreGaugeGerm
  fun_prop

/-- The coefficient produced by the Serre derivative at width `h`, weight `k`, and shift `r`.
The finite interval is exactly `m ≥ 1` and `n - h m ≥ n₀`. -/
public def serreLaurentCoeff (h : ℕ+) (k : ℤ) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (n : ℤ) : ℂ :=
  ((((n : ℂ) + r) / (h : ℂ)) - (k : ℂ) / 12) * a n +
    2 * (k : ℂ) * ∑ m ∈ Icc 1 ((n - n₀).toNat / (h : ℕ)),
      (ArithmeticFunction.sigma 1 m : ℂ) * a (n - (h : ℕ) * m)

/-- The explicit shifted Laurent coefficient rule. -/
theorem serreLaurentCoeff_eq (h : ℕ+) (k : ℤ) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (n : ℤ) :
    serreLaurentCoeff h k r n₀ a n =
      ((((n : ℂ) + r) / (h : ℂ)) - (k : ℂ) / 12) * a n +
        2 * (k : ℂ) * ∑ m ∈ Icc 1 ((n - n₀).toNat / (h : ℕ)),
          (ArithmeticFunction.sigma 1 m : ℂ) * a (n - (h : ℕ) * m) := rfl

/-- A Serre derivative creates no coefficient below the supplied Laurent lower bound. -/
theorem serreLaurentCoeff_eq_zero_of_lt (h : ℕ+) (k : ℤ) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ)
    (ha : ∀ n, n < n₀ → a n = 0) {n : ℤ} (hn : n < n₀) :
    serreLaurentCoeff h k r n₀ a n = 0 := by
  rw [serreLaurentCoeff_eq, ha n hn]
  simp [Int.toNat_of_nonpos (sub_nonpos.mpr hn.le)]

/-- For a real shift, if the input has no negative actual exponents, the `E₂` convolution in the
coefficient at an output of nonpositive actual exponent vanishes: every term has a negative actual
exponent. -/
theorem sum_sigma_mul_eq_zero_of_actualExponent_nonpos (h : ℕ+) (r : ℝ) (n₀ : ℤ) (a : ℤ → ℂ)
    (ha : ∀ n : ℤ, (n : ℝ) + r < 0 → a n = 0) {n : ℤ} (hn : (n : ℝ) + r ≤ 0) :
    ∑ m ∈ Icc 1 ((n - n₀).toNat / (h : ℕ)),
      (ArithmeticFunction.sigma 1 m : ℂ) * a (n - (h : ℕ) * m) = 0 := by
  refine sum_eq_zero fun m hm ↦ ?_
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
  have hhpos : 0 < (h : ℝ) := by positivity
  rw [ha (n - (h : ℕ) * m) (by push_cast; nlinarith [mul_pos hhpos hmpos]), mul_zero]

/-- For a real shift, absence of negative actual exponents is preserved. -/
theorem serreLaurentCoeff_eq_zero_of_actualExponent_neg (h : ℕ+) (k : ℤ) (r : ℝ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n : ℤ, (n : ℝ) + r < 0 → a n = 0) {n : ℤ}
    (hn : (n : ℝ) + r < 0) : serreLaurentCoeff h k r n₀ a n = 0 := by
  rw [serreLaurentCoeff_eq, ha n hn,
    sum_sigma_mul_eq_zero_of_actualExponent_nonpos h r n₀ a ha hn.le]
  ring

/-- For a real shift, absence of nonpositive actual exponents is preserved.  This is the cusp
condition; unlike the preceding theorem it includes actual exponent zero. -/
theorem serreLaurentCoeff_eq_zero_of_actualExponent_nonpos (h : ℕ+) (k : ℤ) (r : ℝ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n : ℤ, (n : ℝ) + r ≤ 0 → a n = 0) {n : ℤ}
    (hn : (n : ℝ) + r ≤ 0) : serreLaurentCoeff h k r n₀ a n = 0 := by
  rw [serreLaurentCoeff_eq, ha n hn,
    sum_sigma_mul_eq_zero_of_actualExponent_nonpos h r n₀ a (fun m hm ↦ ha m hm.le) hn]
  ring

/-- At actual exponent zero, the convolution only sees negative actual exponents.  Thus the zero
coefficient is exactly the constant `E₂` contribution, and vanishes under the cusp condition. -/
theorem serreLaurentCoeff_of_actualExponent_zero (h : ℕ+) (k : ℤ) (r : ℝ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n : ℤ, (n : ℝ) + r < 0 → a n = 0) {n : ℤ}
    (hn : (n : ℝ) + r = 0) :
    serreLaurentCoeff h k r n₀ a n = -(k : ℂ) / 12 * a n := by
  rw [serreLaurentCoeff_eq, sum_sigma_mul_eq_zero_of_actualExponent_nonpos h r n₀ a ha hn.le,
    show (n : ℂ) + (r : ℂ) = 0 by exact_mod_cast hn]
  ring

/-- The negative actual-exponent support of the output is finite. -/
theorem finite_serreLaurentCoeff_actualExponent_neg (h : ℕ+) (k : ℤ) (r : ℝ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n, n < n₀ → a n = 0) :
    Set.Finite {n : ℤ | serreLaurentCoeff h k r n₀ a n ≠ 0 ∧ (n : ℝ) + r < 0} := by
  refine (Set.finite_Ico n₀ ⌈-r⌉).subset ?_
  intro n hn
  change n₀ ≤ n ∧ n < ⌈-r⌉
  constructor
  · by_contra hlow
    exact hn.1 (serreLaurentCoeff_eq_zero_of_lt h k r n₀ a ha (lt_of_not_ge hlow))
  · rw [Int.lt_ceil]
    linarith [hn.2]

/-- The reindexed finite `E₂` fiber is exactly the constant and positive-mode part of the
shifted Serre coefficient at output index `n₀ + t`. -/
theorem neg_weight_mul_e2Fiber_eq_serreLaurentConvolution (h : ℕ+) (k : ℤ) (r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) (t : ℕ) (τ : ℍ) :
    -(k : ℂ) / 12 * (∑ m : Fin (t / (h : ℕ) + 1),
        (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
          shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ) =
      -(k : ℂ) / 12 * a (n₀ + t) *
          exp (2 * Real.pi * I *
            (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / (h : ℂ)) * τ) +
        2 * (k : ℂ) *
          (∑ m ∈ Icc 1 (t / (h : ℕ)),
            (ArithmeticFunction.sigma 1 m : ℂ) *
              a (n₀ + (t : ℤ) - ((h : ℕ) * m : ℕ))) *
          exp (2 * Real.pi * I *
            (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / (h : ℂ)) * τ) := by
  let f : ℕ → ℂ := fun m =>
    (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
      shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ
  change -(k : ℂ) / 12 * (∑ m : Fin (t / (h : ℕ) + 1), f m) = _
  rw [Fin.sum_univ_eq_sum_range]
  dsimp only [f]
  have hrange : range (t / (h : ℕ) + 1) = insert 0 (Icc 1 (t / (h : ℕ))) := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _),
      zero_add]
  rw [hrange, sum_insert (by simp), mul_add]
  have hzero : -(k : ℂ) / 12 *
      ((coeff 0 formalE2 • cexp (2 * Real.pi * I * τ) ^ 0) *
        shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * 0) τ) =
    -(k : ℂ) / 12 * a (n₀ + t) *
      exp (2 * Real.pi * I *
        (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / (h : ℂ)) * τ) := by
    simp [shiftedLaurentTerm]
    ring_nf
  rw [hzero]
  congr 1
  calc
    -(k : ℂ) / 12 *
        (∑ m ∈ Icc 1 (t / (h : ℕ)),
          (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
            shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ) =
      ∑ m ∈ Icc 1 (t / (h : ℕ)),
        -(k : ℂ) / 12 *
          ((coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
            shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ) := by
        rw [Finset.mul_sum]
    _ = ∑ m ∈ Icc 1 (t / (h : ℕ)),
        (2 * (k : ℂ) * (ArithmeticFunction.sigma 1 m : ℂ) *
          a (n₀ + (t : ℤ) - ((h : ℕ) * m : ℕ))) *
            exp (2 * Real.pi * I *
              (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / (h : ℂ)) * τ) := by
      apply sum_congr rfl
      intro m hm
      have hm' := Finset.mem_Icc.mp hm
      simpa only [mul_assoc] using
        neg_weight_mul_formalE2_mul_shiftedLaurentTerm_reindex h k r n₀ a t m hm'.2
          (Nat.ne_of_gt hm'.1) τ
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      simp only [mul_assoc]

/-- At each reindexed output mode, the differentiated term plus its complete finite `E₂` fiber
is exactly the exponential carrying the explicit shifted Serre coefficient. -/
theorem serreLaurentCoeff_mul_exp_eq_normalizedTerm_add_e2Fiber (h : ℕ+) (k : ℤ) (r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) (t : ℕ) (τ : ℍ) :
    serreLaurentCoeff h k r n₀ a (n₀ + t) *
        exp (2 * Real.pi * I *
          (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / (h : ℂ)) * τ) =
      (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / (h : ℂ)) *
          shiftedLaurentTerm h r n₀ a t τ +
        -(k : ℂ) / 12 * (∑ m : Fin (t / (h : ℕ) + 1),
          (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
            shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ) := by
  rw [neg_weight_mul_e2Fiber_eq_serreLaurentConvolution]
  rw [serreLaurentCoeff_eq]
  simp only [shiftedLaurentTerm]
  have hindex : ((n₀ + (t : ℤ) - n₀).toNat / (h : ℕ)) = t / (h : ℕ) := by
    simp
  rw [hindex]
  push_cast
  ring_nf

/-- Under the same normal-convergence majorants used for the native derivative and product,
the explicit shifted Serre coefficients are the actual coefficients of the native Serre
derivative, not merely a formal convolution. -/
theorem hasSum_serreLaurentCoeff_mul_exp (h : ℕ+) (k : ℤ) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) {U : Set ℂ} {u : ℕ → ℝ} (hu : Summable u) (hU : IsOpen U)
    (hFmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm h r n₀ a j z‖ ≤ u j) (τ : ℍ)
    (hτ : (τ : ℂ) ∈ U) :
    HasSum (fun t : ℕ ↦ serreLaurentCoeff h k r n₀ a (n₀ + t) *
      exp (2 * Real.pi * I *
        (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / (h : ℂ)) * τ))
      (Derivative.serreDerivative (k : ℂ) (shiftedLaurentFunction h r n₀ a) τ) := by
  have hF : Summable fun j ↦ ‖shiftedLaurentTerm h r n₀ a j τ‖ :=
    hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ hFmaj j τ hτ
  have hder := hasSum_normalizedDeriv_shiftedLaurentFunction h r n₀ a hu hU hFmaj τ hτ
  have hprod := hasSum_formalE2_mul_shiftedLaurentTerm_reindex h r n₀ a τ hF
  have hsum := hder.add (hprod.mul_left (-(k : ℂ) / 12))
  have hout := HasSum.congr_fun hsum fun t ↦
    serreLaurentCoeff_mul_exp_eq_normalizedTerm_add_e2Fiber h k r n₀ a t τ
  convert hout using 1
  rw [Derivative.serreDerivative_apply]
  simp only [shiftedLaurentFunction, shiftedLaurentSum]
  ring

end TauCeti.Terry
