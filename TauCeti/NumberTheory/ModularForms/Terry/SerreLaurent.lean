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

open Complex Filter Finset UpperHalfPlane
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

/-- The exponential carrying the complex shift. -/
public def shiftFactor (h : ℕ+) (r : ℂ) (z : ℂ) : ℂ :=
  exp (2 * Real.pi * I * r / (h : ℂ) * z)

/-- The ordinary Laurent gauge, expressed using the actual local parameter. -/
public def gaugeLaurentSum (h : ℕ+) (n₀ : ℤ) (a : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, a (n₀ + j) * Function.Periodic.qParam (h : ℝ) z ^ (n₀ + j : ℤ)

/-- Each shifted exponential is the shift factor times the corresponding integer Laurent mode. -/
theorem shiftFactor_mul_laurentTerm (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ)
    (j : ℕ) (z : ℂ) :
    shiftFactor h r z *
        (a (n₀ + j) * Function.Periodic.qParam (h : ℝ) z ^ (n₀ + j : ℤ)) =
      shiftedLaurentTerm h r n₀ a j z := by
  rw [TauCeti.Periodic.qParam_zpow]
  simp only [shiftFactor, shiftedLaurentTerm]
  calc
    exp (2 * Real.pi * I * r / (h : ℂ) * z) *
        (a (n₀ + j) * exp (2 * Real.pi * I * (n₀ + j : ℤ) * z / (h : ℂ))) =
      a (n₀ + j) * (exp (2 * Real.pi * I * r / (h : ℂ) * z) *
        exp (2 * Real.pi * I * (n₀ + j : ℤ) * z / (h : ℂ))) := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 2
      ring

/-- The shifted sum is an actual function of the required form `exp(2πirz/h) g(q_h(z))`; no
branch of a fractional power of `q_h` is introduced. -/
theorem shiftedLaurentSum_eq_shiftFactor_mul_gaugeLaurentSum (h : ℕ+) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) (z : ℂ) :
    shiftedLaurentSum h r n₀ a z = shiftFactor h r z * gaugeLaurentSum h n₀ a z := by
  rw [shiftedLaurentSum, gaugeLaurentSum, ← tsum_mul_left]
  exact tsum_congr fun j ↦ (shiftFactor_mul_laurentTerm h r n₀ a j z).symm

/-- The shifted Laurent tail restricted to the upper half-plane. -/
public def shiftedLaurentFunction (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) : ℍ → ℂ :=
  fun τ ↦ shiftedLaurentSum h r n₀ a τ

/-- An actual shifted cusp function `exp(2πirτ/h) g(q_h(τ))`. -/
public def shiftedGaugeFunction (h : ℕ+) (r : ℂ) (g : ℂ → ℂ) : ℍ → ℂ :=
  fun τ ↦ shiftFactor h r τ * g (Function.Periodic.qParam (h : ℝ) τ)

/-- The derivative of the exponential shift factor. -/
theorem hasDerivAt_shiftFactor (h : ℕ+) (r z : ℂ) :
    HasDerivAt (shiftFactor h r)
      (2 * Real.pi * I * r / (h : ℂ) * shiftFactor h r z) z := by
  convert (Complex.hasDerivAt_exp _).comp z
    (hasDerivAt_const_mul (2 * Real.pi * I * r / (h : ℂ))) using 1
  · ext w
    simp only [shiftFactor, Function.comp_apply]
  · simp only [shiftFactor]
    ring

/-- The complex-plane chain rule for an actual shifted cusp function. -/
theorem hasDerivAt_shiftFactor_mul_comp_qParam (h : ℕ+) (r : ℂ) {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g (Function.Periodic.qParam (h : ℝ) z)) :
    HasDerivAt
      (fun w ↦ shiftFactor h r w * g (Function.Periodic.qParam (h : ℝ) w))
      (2 * Real.pi * I * shiftFactor h r z *
        (r * g (Function.Periodic.qParam (h : ℝ) z) +
          Function.Periodic.qParam (h : ℝ) z *
            deriv g (Function.Periodic.qParam (h : ℝ) z)) / (h : ℂ)) z := by
  convert (hasDerivAt_shiftFactor h r z).mul
    (hg.hasDerivAt.comp z (TauCeti.Periodic.hasDerivAt_qParam (h : ℝ) z)) using 1
  · ext w
    rfl
  · simp only [Function.comp_apply]
    push_cast
    ring

/-- Native normalized differentiation of the actual shifted cusp function. -/
theorem normalizedDeriv_shiftedGaugeFunction (h : ℕ+) (r : ℂ) {g : ℂ → ℂ} (τ : ℍ)
    (hg : DifferentiableAt ℂ g (Function.Periodic.qParam (h : ℝ) τ)) :
    Derivative.normalizedDerivOfComplex (shiftedGaugeFunction h r g) τ =
      shiftFactor h r τ *
        (r * g (Function.Periodic.qParam (h : ℝ) τ) +
          Function.Periodic.qParam (h : ℝ) τ *
            deriv g (Function.Periodic.qParam (h : ℝ) τ)) / (h : ℂ) := by
  have hcomp : (shiftedGaugeFunction h r g ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      fun z ↦ shiftFactor h r z * g (Function.Periodic.qParam (h : ℝ) z) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp [shiftedGaugeFunction, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  rw [Derivative.normalizedDerivOfComplex, hcomp.deriv_eq,
    (hasDerivAt_shiftFactor_mul_comp_qParam h r hg).deriv]
  field_simp [Complex.I_ne_zero, Real.pi_ne_zero, show (h : ℂ) ≠ 0 by positivity]

/-- Removing the shift from the native Serre derivative gives the expected `r`-gauge formula. -/
theorem shiftFactor_mul_serreDerivative_shiftedGaugeFunction (h : ℕ+) (k : ℤ) (r : ℂ)
    {g : ℂ → ℂ} (τ : ℍ)
    (hg : DifferentiableAt ℂ g (Function.Periodic.qParam (h : ℝ) τ)) :
    shiftFactor h (-r) τ *
        Derivative.serreDerivative (k : ℂ) (shiftedGaugeFunction h r g) τ =
      (r * g (Function.Periodic.qParam (h : ℝ) τ) +
          Function.Periodic.qParam (h : ℝ) τ *
            deriv g (Function.Periodic.qParam (h : ℝ) τ)) / (h : ℂ) -
        (k : ℂ) / 12 * EisensteinSeries.E2 τ *
          g (Function.Periodic.qParam (h : ℝ) τ) := by
  have hshift : shiftFactor h (-r) τ * shiftFactor h r τ = 1 := by
    simp only [shiftFactor, ← Complex.exp_add]
    convert Complex.exp_zero using 1
    ring
  rw [Derivative.serreDerivative_apply, normalizedDeriv_shiftedGaugeFunction h r τ hg]
  simp only [shiftedGaugeFunction]
  calc
    shiftFactor h (-r) τ *
        (shiftFactor h r τ *
            (r * g (Function.Periodic.qParam (h : ℝ) τ) +
              Function.Periodic.qParam (h : ℝ) τ *
                deriv g (Function.Periodic.qParam (h : ℝ) τ)) / (h : ℂ) -
          (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ *
            (shiftFactor h r τ * g (Function.Periodic.qParam (h : ℝ) τ))) =
        (shiftFactor h (-r) τ * shiftFactor h r τ) *
          (r * g (Function.Periodic.qParam (h : ℝ) τ) +
            Function.Periodic.qParam (h : ℝ) τ *
              deriv g (Function.Periodic.qParam (h : ℝ) τ)) / (h : ℂ) -
        (k : ℂ) / 12 * EisensteinSeries.E2 τ *
          (shiftFactor h (-r) τ * shiftFactor h r τ) *
            g (Function.Periodic.qParam (h : ℝ) τ) := by ring
    _ = _ := by rw [hshift]; ring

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
  exact fun j z _ ↦ (hasDerivAt_shiftedLaurentTerm h r n₀ a j z).differentiableAt.differentiableWithinAt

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
      shiftedLaurentSum h r n₀ a := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp [shiftedLaurentFunction, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  rw [Derivative.normalizedDerivOfComplex, hcomp.deriv_eq]
  convert hsum.mul_left ((2 * Real.pi * I)⁻¹) using 1
  · funext j
    field_simp [Complex.I_ne_zero, Real.pi_ne_zero]

/-- The terms in the native `E₂` expansion, written as a complex product rather than a scalar
action. -/
public def e2Term (m : ℕ) (τ : ℍ) : ℂ :=
  (if m = 0 then 1 else -24 * ArithmeticFunction.sigma 1 m : ℂ) *
    Function.Periodic.qParam 1 τ ^ m

/-- A positive Fourier mode of `E₂`, multiplied by the shifted input mode at `n - hm`,
contributes exactly `2k σ₁(m) a(n-hm)` to the actual shifted exponential at output index `n`.
This is the termwise analytic reindexing behind the finite coefficient convolution. -/
theorem neg_weight_mul_e2Term_mul_shiftedLaurentMode (h : ℕ+) (k : ℤ) (r : ℂ)
    (a : ℤ → ℂ) (n : ℤ) (m : ℕ) (hm : m ≠ 0) (τ : ℍ) :
    -(k : ℂ) / 12 * e2Term m τ *
        shiftedLaurentMode h r a (n - (h : ℕ) * m) τ =
      2 * (k : ℂ) * (ArithmeticFunction.sigma 1 m : ℂ) *
        a (n - (h : ℕ) * m) *
          exp (2 * Real.pi * I * (((n : ℂ) + r) / (h : ℂ)) * τ) := by
  have hq : Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ m =
      exp (2 * Real.pi * I * (m : ℂ) * τ) := by
    rw [← zpow_natCast, TauCeti.Periodic.qParam_zpow]
    norm_num
  simp only [e2Term, hm, ↓reduceIte]
  rw [hq]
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
theorem neg_weight_mul_e2Term_mul_shiftedLaurentTerm_reindex (h : ℕ+) (k : ℤ) (r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) (t m : ℕ) (hm : m ≤ t / (h : ℕ)) (hm0 : m ≠ 0) (τ : ℍ) :
    -(k : ℂ) / 12 * e2Term m τ *
        shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ =
      2 * (k : ℂ) * (ArithmeticFunction.sigma 1 m : ℂ) *
        a (n₀ + (t : ℤ) - ((h : ℕ) * m : ℕ)) *
          exp (2 * Real.pi * I *
            (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / (h : ℂ)) * τ) := by
  have hmul : (h : ℕ) * m ≤ t := by
    have := (Nat.le_div_iff_mul_le (show 0 < (h : ℕ) by positivity)).1 hm
    simpa [Nat.mul_comm] using this
  have hsub : (t - (h : ℕ) * m) + (h : ℕ) * m = t := Nat.sub_add_cancel hmul
  have hsubz : ((t - (h : ℕ) * m : ℕ) : ℤ) + (((h : ℕ) * m : ℕ) : ℤ) = (t : ℤ) := by
    exact_mod_cast hsub
  have hindex : n₀ + ((t - (h : ℕ) * m : ℕ) : ℤ) =
      n₀ + (t : ℤ) - ((h : ℕ) * m : ℕ) := by
    omega
  rw [shiftedLaurentTerm_eq_mode, hindex]
  exact neg_weight_mul_e2Term_mul_shiftedLaurentMode h k r a (n₀ + t) m hm0 τ

/-- The native analytic `E₂` expansion in the form used by the product calculation. -/
theorem hasSum_e2Term (τ : ℍ) : HasSum (fun m ↦ e2Term m τ) (EisensteinSeries.E2 τ) := by
  simpa only [e2Term, smul_eq_mul, Function.Periodic.qParam, ofReal_one, div_one] using
    EisensteinSeries.hasSum_qExpansion_E2 (z := τ)

/-- The product of the native `E₂` expansion and a shifted Laurent germ is an actual normally
convergent double series.  This is the analytic product step behind the coefficient convolution. -/
theorem hasSum_e2Term_mul_shiftedLaurentTerm (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ)
    (τ : ℍ) (hE : Summable fun m ↦ ‖e2Term m τ‖)
    (hF : Summable fun j ↦ ‖shiftedLaurentTerm h r n₀ a j τ‖) :
    HasSum (fun p : ℕ × ℕ ↦ e2Term p.1 τ * shiftedLaurentTerm h r n₀ a p.2 τ)
      (EisensteinSeries.E2 τ * shiftedLaurentSum h r n₀ a τ) := by
  exact (hasSum_e2Term τ).mul hF.of_norm.hasSum (summable_mul_of_summable_norm hE hF)

/-- The finite fiber of pairs satisfying `h * m + j = t`, parametrized by the possible
nonnegative `E₂` mode `m`. -/
private def widthFiberEquiv (h : ℕ+) (t : ℕ) :
    {p : ℕ × ℕ // (h : ℕ) * p.1 + p.2 = t} ≃ Fin (t / (h : ℕ) + 1) where
  toFun p := ⟨p.1.1, by
    have hp : (h : ℕ) * p.1.1 + p.1.2 = t := p.2
    have hmul' : (h : ℕ) * p.1.1 ≤ t :=
      (Nat.le_add_right ((h : ℕ) * p.1.1) p.1.2).trans_eq hp
    have hmul : p.1.1 * (h : ℕ) ≤ t := by simpa [Nat.mul_comm] using hmul'
    have hm : p.1.1 ≤ t / (h : ℕ) :=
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
    · have hp : (h : ℕ) * p.1.1 + p.1.2 = t := p.2
      change t - (h : ℕ) * p.1.1 = p.1.2
      calc
        t - (h : ℕ) * p.1.1 =
            ((h : ℕ) * p.1.1 + p.1.2) - (h : ℕ) * p.1.1 := by rw [hp]
        _ = p.1.2 := Nat.add_sub_cancel_left _ _
  right_inv m := Fin.ext rfl

/-- Regroup the normally convergent `E₂`--Laurent product by its actual output exponent.
The `t`-th fiber is finite because its pairs satisfy `h * m + j = t`. -/
theorem hasSum_e2Term_mul_shiftedLaurentTerm_reindex (h : ℕ+) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) (τ : ℍ) (hE : Summable fun m ↦ ‖e2Term m τ‖)
    (hF : Summable fun j ↦ ‖shiftedLaurentTerm h r n₀ a j τ‖) :
    HasSum
      (fun t : ℕ ↦ ∑ m : Fin (t / (h : ℕ) + 1),
        e2Term m τ * shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ)
      (EisensteinSeries.E2 τ * shiftedLaurentSum h r n₀ a τ) := by
  have hprod := hasSum_e2Term_mul_shiftedLaurentTerm h r n₀ a τ hE hF
  have hfiber := hprod.tsum_fiberwise (fun p : ℕ × ℕ ↦ (h : ℕ) * p.1 + p.2)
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
        e2Term m τ * shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ) =
      ∑' m : Fin (t / (h : ℕ) + 1),
        e2Term m τ * shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ :=
        (tsum_fintype _).symm
    _ = ∑' p : {p : ℕ × ℕ //
        p ∈ (fun q ↦ (h : ℕ) * q.1 + q.2) ⁻¹' {t}},
        e2Term (e p) τ *
          shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * (e p)) τ :=
      (e.tsum_eq _).symm
    _ = ∑' p : {p : ℕ × ℕ //
        p ∈ (fun q ↦ (h : ℕ) * q.1 + q.2) ⁻¹' {t}},
        e2Term p.1.1 τ * shiftedLaurentTerm h r n₀ a p.1.2 τ := by
      apply tsum_congr
      intro p
      have hp : (h : ℕ) * p.1.1 + p.1.2 = t :=
        Set.mem_singleton_iff.mp p.2
      change e2Term p.1.1 τ *
          shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * p.1.1) τ =
        e2Term p.1.1 τ * shiftedLaurentTerm h r n₀ a p.1.2 τ
      congr 2
      calc
        t - (h : ℕ) * p.1.1 =
            ((h : ℕ) * p.1.1 + p.1.2) - (h : ℕ) * p.1.1 := by rw [hp]
        _ = p.1.2 := Nat.add_sub_cancel_left _ _

/-- Uniform summable majorants on an open set give the `E₂`--Laurent product at every point of
that set.  Thus the pointwise Cauchy product above is obtained from normal convergence on a
smaller domain, rather than being assumed independently at the selected point. -/
theorem hasSum_e2Term_mul_shiftedLaurentTerm_of_summable_norm (h : ℕ+) (r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) {U : Set ℂ} {e u : ℕ → ℝ} (he : Summable e) (hu : Summable u)
    (hEmaj : ∀ m z, z ∈ U → ‖e2Term m (UpperHalfPlane.ofComplex z)‖ ≤ e m)
    (hFmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm h r n₀ a j z‖ ≤ u j) (τ : ℍ)
    (hτ : (τ : ℂ) ∈ U) :
    HasSum (fun p : ℕ × ℕ ↦ e2Term p.1 τ * shiftedLaurentTerm h r n₀ a p.2 τ)
      (EisensteinSeries.E2 τ * shiftedLaurentSum h r n₀ a τ) := by
  apply hasSum_e2Term_mul_shiftedLaurentTerm h r n₀ a τ
  · exact he.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ by simpa using hEmaj m τ hτ)
  · exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ hFmaj j τ hτ

/-- The native Serre derivative of the actual shifted Laurent function is the difference of the
normally convergent differentiated series and the normally convergent `E₂` product series. -/
theorem serreDerivative_shiftedLaurentFunction_eq_tsum (h : ℕ+) (k : ℤ) (r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) {U : Set ℂ} {u : ℕ → ℝ} (hu : Summable u) (hU : IsOpen U)
    (hmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm h r n₀ a j z‖ ≤ u j) (τ : ℍ)
    (hτ : (τ : ℂ) ∈ U) (hE : Summable fun m ↦ ‖e2Term m τ‖) :
    Derivative.serreDerivative (k : ℂ) (shiftedLaurentFunction h r n₀ a) τ =
      (∑' j : ℕ, ((((n₀ + j : ℤ) : ℂ) + r) / (h : ℂ)) *
        shiftedLaurentTerm h r n₀ a j τ) -
      (k : ℂ) / 12 * ∑' p : ℕ × ℕ,
        e2Term p.1 τ * shiftedLaurentTerm h r n₀ a p.2 τ := by
  rw [Derivative.serreDerivative_apply,
    (hasSum_normalizedDeriv_shiftedLaurentFunction h r n₀ a hu hU hmaj τ hτ).tsum_eq,
    (hasSum_e2Term_mul_shiftedLaurentTerm h r n₀ a τ hE
      (hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ hmaj j τ hτ)).tsum_eq]
  simp only [shiftedLaurentFunction, shiftedLaurentSum]
  ring

/-- The complete native Serre identity under uniform summable majorants on the same smaller open
domain.  Both termwise differentiation and the `E₂` product are therefore justified by normal
convergence on that domain. -/
theorem serreDerivative_shiftedLaurentFunction_eq_tsum_of_summable_norm (h : ℕ+) (k : ℤ)
    (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) {U : Set ℂ} {e u : ℕ → ℝ} (he : Summable e)
    (hu : Summable u) (hU : IsOpen U)
    (hEmaj : ∀ m z, z ∈ U → ‖e2Term m (UpperHalfPlane.ofComplex z)‖ ≤ e m)
    (hFmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm h r n₀ a j z‖ ≤ u j) (τ : ℍ)
    (hτ : (τ : ℂ) ∈ U) :
    Derivative.serreDerivative (k : ℂ) (shiftedLaurentFunction h r n₀ a) τ =
      (∑' j : ℕ, ((((n₀ + j : ℤ) : ℂ) + r) / (h : ℂ)) *
        shiftedLaurentTerm h r n₀ a j τ) -
      (k : ℂ) / 12 * ∑' p : ℕ × ℕ,
        e2Term p.1 τ * shiftedLaurentTerm h r n₀ a p.2 τ := by
  apply serreDerivative_shiftedLaurentFunction_eq_tsum h k r n₀ a hu hU hFmaj τ hτ
  exact he.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ by simpa using hEmaj m τ hτ)

/-- The meromorphic germ obtained after removing the shift from a Serre derivative. -/
public def serreGaugeGerm (h : ℕ+) (k : ℤ) (r : ℂ) (E g : ℂ → ℂ) (q : ℂ) : ℂ :=
  (q * deriv g q + r * g q) / (h : ℂ) - (k : ℂ) / 12 * E q * g q

/-- The analytic germ formula agrees pointwise with the gauge of the native Serre derivative
whenever `E` represents the native `E₂` function in the supplied cusp coordinate. -/
theorem shiftFactor_mul_serreDerivative_eq_serreGaugeGerm (h : ℕ+) (k : ℤ) (r : ℂ)
    {E g : ℂ → ℂ} (τ : ℍ)
    (hg : DifferentiableAt ℂ g (Function.Periodic.qParam (h : ℝ) τ))
    (hE : E (Function.Periodic.qParam (h : ℝ) τ) = EisensteinSeries.E2 τ) :
    shiftFactor h (-r) τ *
        Derivative.serreDerivative (k : ℂ) (shiftedGaugeFunction h r g) τ =
      serreGaugeGerm h k r E g (Function.Periodic.qParam (h : ℝ) τ) := by
  rw [shiftFactor_mul_serreDerivative_shiftedGaugeFunction h k r τ hg]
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

/-- For a real shift, absence of negative actual exponents is preserved. -/
theorem serreLaurentCoeff_eq_zero_of_actualExponent_neg (h : ℕ+) (k : ℤ) (r : ℝ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n : ℤ, (n : ℝ) + r < 0 → a n = 0) {n : ℤ}
    (hn : (n : ℝ) + r < 0) : serreLaurentCoeff h k r n₀ a n = 0 := by
  rw [serreLaurentCoeff_eq, ha n hn]
  simp only [mul_zero, zero_add]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro m hm
  rw [ha]
  norm_num at hm ⊢
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
  have hhpos : 0 < (h : ℝ) := by positivity
  push_cast
  nlinarith

/-- For a real shift, absence of nonpositive actual exponents is preserved.  This is the cusp
condition; unlike the preceding theorem it includes actual exponent zero. -/
theorem serreLaurentCoeff_eq_zero_of_actualExponent_nonpos (h : ℕ+) (k : ℤ) (r : ℝ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n : ℤ, (n : ℝ) + r ≤ 0 → a n = 0) {n : ℤ}
    (hn : (n : ℝ) + r ≤ 0) : serreLaurentCoeff h k r n₀ a n = 0 := by
  rw [serreLaurentCoeff_eq, ha n hn]
  simp only [mul_zero, zero_add]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro m hm
  rw [ha]
  norm_num at hm ⊢
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
  have hhpos : 0 < (h : ℝ) := by positivity
  push_cast
  nlinarith

/-- At actual exponent zero, the convolution only sees negative actual exponents.  Thus the zero
coefficient is exactly the constant `E₂` contribution, and vanishes under the cusp condition. -/
theorem serreLaurentCoeff_of_actualExponent_zero (h : ℕ+) (k : ℤ) (r : ℝ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n : ℤ, (n : ℝ) + r < 0 → a n = 0) {n : ℤ}
    (hn : (n : ℝ) + r = 0) :
    serreLaurentCoeff h k r n₀ a n = -(k : ℂ) / 12 * a n := by
  rw [serreLaurentCoeff_eq]
  have hsum : ∑ m ∈ Icc 1 ((n - n₀).toNat / (h : ℕ)),
      (ArithmeticFunction.sigma 1 m : ℂ) * a (n - (h : ℕ) * m) = 0 := by
    apply sum_eq_zero
    intro m hm
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
    have hhpos : 0 < (h : ℝ) := by positivity
    have hprod : 0 < (h : ℝ) * (m : ℝ) := mul_pos hhpos hmpos
    rw [ha (n - (h : ℕ) * m) (by
      push_cast
      nlinarith [hprod])]
    simp
  rw [hsum]
  simp only [mul_zero, add_zero]
  rw [show (n : ℂ) + (r : ℂ) = 0 by exact_mod_cast hn]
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

/-- Algebraic grouping of the derivative term, the constant term of `E₂`, and its positive
Fourier modes at one output exponent.  Together with the two normal-convergence theorems above,
this is the analytic-to-coefficient bridge, rather than a merely formal convolution assertion. -/
theorem serreLaurentCoeff_mul_exp (h : ℕ+) (k : ℤ) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ)
    (n : ℤ) (z : ℂ) :
    serreLaurentCoeff h k r n₀ a n *
        exp (2 * Real.pi * I * (((n : ℂ) + r) / (h : ℂ)) * z) =
      ((((n : ℂ) + r) / (h : ℂ)) - (k : ℂ) / 12) * a n *
        exp (2 * Real.pi * I * (((n : ℂ) + r) / (h : ℂ)) * z) +
      2 * (k : ℂ) * ∑ m ∈ Icc 1 ((n - n₀).toNat / (h : ℕ)),
        (ArithmeticFunction.sigma 1 m : ℂ) * a (n - (h : ℕ) * m) *
          exp (2 * Real.pi * I * (((n : ℂ) + r) / (h : ℂ)) * z) := by
  rw [serreLaurentCoeff_eq, add_mul]
  congr 1
  calc
    (2 * (k : ℂ) * ∑ m ∈ Icc 1 ((n - n₀).toNat / (h : ℕ)),
        (ArithmeticFunction.sigma 1 m : ℂ) * a (n - (h : ℕ) * m)) *
        exp (2 * Real.pi * I * (((n : ℂ) + r) / (h : ℂ)) * z) =
      2 * (k : ℂ) *
        ((∑ m ∈ Icc 1 ((n - n₀).toNat / (h : ℕ)),
          (ArithmeticFunction.sigma 1 m : ℂ) * a (n - (h : ℕ) * m)) *
            exp (2 * Real.pi * I * (((n : ℂ) + r) / (h : ℂ)) * z)) := by ring
    _ = _ := by rw [Finset.sum_mul]

/-- The reindexed finite `E₂` fiber is exactly the constant and positive-mode part of the
shifted Serre coefficient at output index `n₀ + t`. -/
theorem neg_weight_mul_e2Fiber_eq_serreLaurentConvolution (h : ℕ+) (k : ℤ) (r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) (t : ℕ) (τ : ℍ) :
    -(k : ℂ) / 12 * (∑ m : Fin (t / (h : ℕ) + 1),
        e2Term m τ * shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ) =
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
    e2Term m τ * shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ
  change -(k : ℂ) / 12 * (∑ m : Fin (t / (h : ℕ) + 1), f m) = _
  rw [Fin.sum_univ_eq_sum_range]
  dsimp only [f]
  have hrange : range (t / (h : ℕ) + 1) = insert 0 (Icc 1 (t / (h : ℕ))) := by
    ext m
    simp only [mem_range, mem_insert, mem_Icc]
    constructor
    · intro hm
      by_cases hm0 : m = 0
      · exact Or.inl hm0
      · exact Or.inr ⟨Nat.one_le_iff_ne_zero.mpr hm0, Nat.lt_succ_iff.mp hm⟩
    · rintro (rfl | hm)
      · exact Nat.zero_lt_succ _
      · exact Nat.lt_succ_of_le hm.2
  rw [hrange, sum_insert (by simp), mul_add]
  have hzero : -(k : ℂ) / 12 *
      (e2Term 0 τ * shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * 0) τ) =
    -(k : ℂ) / 12 * a (n₀ + t) *
      exp (2 * Real.pi * I *
        (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / (h : ℂ)) * τ) := by
    simp [e2Term, shiftedLaurentTerm]
    ring_nf
  rw [hzero]
  congr 1
  calc
    -(k : ℂ) / 12 *
        (∑ m ∈ Icc 1 (t / (h : ℕ)),
          e2Term m τ * shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ) =
      ∑ m ∈ Icc 1 (t / (h : ℕ)),
        -(k : ℂ) / 12 *
          (e2Term m τ * shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ) := by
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
        neg_weight_mul_e2Term_mul_shiftedLaurentTerm_reindex h k r n₀ a t m hm'.2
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
          e2Term m τ * shiftedLaurentTerm h r n₀ a (t - (h : ℕ) * m) τ) := by
  rw [neg_weight_mul_e2Fiber_eq_serreLaurentConvolution]
  rw [serreLaurentCoeff_eq]
  simp only [shiftedLaurentTerm]
  have hindex : ((n₀ + (t : ℤ) - n₀).toNat / (h : ℕ)) = t / (h : ℕ) := by
    simp
  rw [hindex]
  push_cast
  ring

/-- Under the same normal-convergence majorants used for the native derivative and product,
the explicit shifted Serre coefficients are the actual coefficients of the native Serre
derivative, not merely a formal convolution. -/
theorem hasSum_serreLaurentCoeff_mul_exp (h : ℕ+) (k : ℤ) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) {U : Set ℂ} {e u : ℕ → ℝ} (he : Summable e) (hu : Summable u)
    (hU : IsOpen U)
    (hEmaj : ∀ m z, z ∈ U → ‖e2Term m (UpperHalfPlane.ofComplex z)‖ ≤ e m)
    (hFmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm h r n₀ a j z‖ ≤ u j) (τ : ℍ)
    (hτ : (τ : ℂ) ∈ U) :
    HasSum (fun t : ℕ ↦ serreLaurentCoeff h k r n₀ a (n₀ + t) *
      exp (2 * Real.pi * I *
        (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / (h : ℂ)) * τ))
      (Derivative.serreDerivative (k : ℂ) (shiftedLaurentFunction h r n₀ a) τ) := by
  have hF : Summable fun j ↦ ‖shiftedLaurentTerm h r n₀ a j τ‖ :=
    hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ hFmaj j τ hτ
  have hE : Summable fun m ↦ ‖e2Term m τ‖ :=
    he.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by simpa using hEmaj m τ hτ
  have hder := hasSum_normalizedDeriv_shiftedLaurentFunction h r n₀ a hu hU hFmaj τ hτ
  have hprod := hasSum_e2Term_mul_shiftedLaurentTerm_reindex h r n₀ a τ hE hF
  have hsum := hder.add (hprod.mul_left (-(k : ℂ) / 12))
  have hout := HasSum.congr_fun hsum fun t ↦
    serreLaurentCoeff_mul_exp_eq_normalizedTerm_add_e2Fiber h k r n₀ a t τ
  convert hout using 1
  rw [Derivative.serreDerivative_apply]
  simp only [shiftedLaurentFunction, shiftedLaurentSum]
  ring

/-- The support conclusions apply componentwise to any finite family of supplied cusp gauges. -/
theorem serreLaurentCoeff_fin_eq_zero_of_actualExponent_nonpos {s : ℕ} (h : Fin s → ℕ+)
    (k : ℤ) (r : Fin s → ℝ) (n₀ : Fin s → ℤ) (a : Fin s → ℤ → ℂ)
    (ha : ∀ i, ∀ n : ℤ, (n : ℝ) + r i ≤ 0 → a i n = 0) (i : Fin s) {n : ℤ}
    (hn : (n : ℝ) + r i ≤ 0) : serreLaurentCoeff (h i) k (r i) (n₀ i) (a i) n = 0 :=
  serreLaurentCoeff_eq_zero_of_actualExponent_nonpos (h i) k (r i) (n₀ i) (a i) (ha i) hn

/-- Every member of a finite family has a finite principal part after applying the shifted Serre
coefficient rule. -/
theorem finite_serreLaurentCoeff_fin_actualExponent_neg {s : ℕ} (h : Fin s → ℕ+)
    (k : ℤ) (r : Fin s → ℝ) (n₀ : Fin s → ℤ) (a : Fin s → ℤ → ℂ)
    (ha : ∀ i n, n < n₀ i → a i n = 0) (i : Fin s) :
    Set.Finite {n : ℤ |
      serreLaurentCoeff (h i) k (r i) (n₀ i) (a i) n ≠ 0 ∧ (n : ℝ) + r i < 0} :=
  finite_serreLaurentCoeff_actualExponent_neg (h i) k (r i) (n₀ i) (a i) (ha i)

end TauCeti.Terry
