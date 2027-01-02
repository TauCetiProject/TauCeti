/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Shift
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Shifted Laurent expansions and their derivatives

A shifted Laurent tail is an exponential series indexed from an integer lower bound.
We identify it with the complex-shift cusp pullback of its Laurent germ and differentiate
it term by term under a uniform summable majorant on an open set. The germ, the sum and its
restriction to the upper half-plane depend only on the coefficients from the lower exponent on,
and lowering the lower exponent past vanishing coefficients does not change them.
-/

public noncomputable section

open Complex Filter UpperHalfPlane
open Function.Periodic (qParam)
open scoped Manifold Topology

namespace TauCeti

/-- A shifted Laurent mode at an arbitrary integer exponent. -/
def shiftedLaurentMode (h : ℝ) (r : ℂ) (a : ℤ → ℂ) (n : ℤ) (z : ℂ) : ℂ :=
  a n * qParam h (((n : ℂ) + r) * z)

/-- Pointwise evaluation of a shifted Laurent mode. -/
@[simp] theorem shiftedLaurentMode_apply (h : ℝ) (r : ℂ) (a : ℤ → ℂ) (n : ℤ) (z : ℂ) :
    shiftedLaurentMode h r a n z =
      a n * qParam h (((n : ℂ) + r) * z) := (rfl)

/-- The `j`-th term of a shifted Laurent tail with lower exponent `n₀`. -/
def shiftedLaurentTerm (h : ℝ) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  shiftedLaurentMode h r a (n₀ + j) z

/-- The tail indexing is the arbitrary shifted mode at `n₀ + j`. -/
@[simp] theorem shiftedLaurentTerm_def (h : ℝ) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ)
    (j : ℕ) (z : ℂ) :
    shiftedLaurentTerm h r n₀ a j z = shiftedLaurentMode h r a (n₀ + j) z := (rfl)

/-- The pointwise sum of a shifted Laurent tail. It is holomorphic on any open set where its terms
have a summable uniform majorant, by `differentiableOn_shiftedLaurentSum_of_summable_norm`. -/
def shiftedLaurentSum (h : ℝ) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, shiftedLaurentTerm h r n₀ a j z

/-- The shifted Laurent sum expanded in its tail index. -/
theorem shiftedLaurentSum_apply (h : ℝ) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (z : ℂ) :
    shiftedLaurentSum h r n₀ a z = ∑' j : ℕ, shiftedLaurentTerm h r n₀ a j z := (rfl)

/-- The Laurent germ `∑ⱼ a (n₀ + j) q ^ (n₀ + j)` in the cusp coordinate `q`. -/
def laurentGerm (n₀ : ℤ) (a : ℤ → ℂ) (q : ℂ) : ℂ :=
  ∑' j : ℕ, a (n₀ + j) * q ^ (n₀ + j : ℤ)

/-- The Laurent germ expanded in its tail index. -/
theorem laurentGerm_apply (n₀ : ℤ) (a : ℤ → ℂ) (q : ℂ) :
    laurentGerm n₀ a q = ∑' j : ℕ, a (n₀ + j) * q ^ (n₀ + j : ℤ) := (rfl)

/-- Only the coefficients at indices `≥ n₀` enter the Laurent germ with lower exponent `n₀`. -/
theorem laurentGerm_congr (n₀ : ℤ) {a b : ℤ → ℂ} (hab : ∀ j, n₀ ≤ j → a j = b j) :
    laurentGerm n₀ a = laurentGerm n₀ b :=
  funext fun _ ↦ tsum_congr fun j ↦ by rw [hab _ (by omega)]

/-- Lowering the lower exponent below the support of the coefficients does not change the
Laurent germ. -/
theorem laurentGerm_eq_of_cutoff_le {n₀' n₀ : ℤ} (a : ℤ → ℂ) (hn₀ : n₀' ≤ n₀)
    (ha : ∀ j < n₀, a j = 0) : laurentGerm n₀' a = laurentGerm n₀ a := by
  -- Both tails reindex the same integer-indexed family, which vanishes below `n₀`.
  have key (m : ℤ) (hm : m ≤ n₀) (q s : ℂ) :
      HasSum (fun j : ℕ ↦ a (m + j) * q ^ (m + j : ℤ)) s ↔ HasSum (fun n ↦ a n * q ^ n) s := by
    rw [hasSum_int_iff_natCast_sub (k := -m) (f := fun n ↦ a n * q ^ n)
      fun j hj ↦ by rw [ha j (by omega), zero_mul]]
    exact Iff.of_eq (congrArg (HasSum · s) (funext fun j ↦ by
      rw [show (j : ℤ) - -m = m + j by ring]))
  funext q
  exact tsum_eq_tsum_of_hasSum_iff_hasSum fun {s} ↦ (key n₀' hn₀ q s).trans (key n₀ le_rfl q s).symm

/-- Each shifted exponential is the complex shift times the corresponding integer Laurent mode. -/
theorem qParam_mul_mul_qParam_zpow_eq_shiftedLaurentTerm (h : ℝ) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) (j : ℕ) (z : ℂ) :
    Function.Periodic.qParam h (r * z) *
        (a (n₀ + j) * Function.Periodic.qParam h z ^ (n₀ + j : ℤ)) =
      shiftedLaurentTerm h r n₀ a j z := by
  rw [shiftedLaurentTerm_def, shiftedLaurentMode_apply, TauCeti.Periodic.qParam_intCast_add_mul]
  exact mul_left_comm _ _ _

/-- The shifted sum is the complex-shift cusp pullback of the Laurent germ; no branch of a
fractional power of `q_h` is introduced. -/
theorem shiftedLaurentSum_eq_complexShiftCuspPullback (h : ℝ) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) (z : ℂ) :
    shiftedLaurentSum h r n₀ a z =
      TauCeti.UpperHalfPlane.complexShiftCuspPullback h r (laurentGerm n₀ a) z := by
  rw [shiftedLaurentSum, TauCeti.UpperHalfPlane.complexShiftCuspPullback_apply, laurentGerm,
    ← tsum_mul_left]
  exact tsum_congr fun j ↦ (qParam_mul_mul_qParam_zpow_eq_shiftedLaurentTerm h r n₀ a j z).symm

/-- Only the coefficients at indices `≥ n₀` enter the shifted Laurent sum with lower
exponent `n₀`. -/
theorem shiftedLaurentSum_congr (h : ℝ) (r : ℂ) (n₀ : ℤ) {a b : ℤ → ℂ}
    (hab : ∀ j, n₀ ≤ j → a j = b j) :
    shiftedLaurentSum h r n₀ a = shiftedLaurentSum h r n₀ b := by
  funext z
  rw [shiftedLaurentSum_eq_complexShiftCuspPullback, shiftedLaurentSum_eq_complexShiftCuspPullback,
    laurentGerm_congr n₀ hab]

/-- Lowering the lower exponent below the support of the coefficients does not change the
shifted Laurent sum. -/
theorem shiftedLaurentSum_eq_of_cutoff_le (h : ℝ) (r : ℂ) {n₀' n₀ : ℤ} (a : ℤ → ℂ)
    (hn₀ : n₀' ≤ n₀) (ha : ∀ j < n₀, a j = 0) :
    shiftedLaurentSum h r n₀' a = shiftedLaurentSum h r n₀ a := by
  funext z
  rw [shiftedLaurentSum_eq_complexShiftCuspPullback, shiftedLaurentSum_eq_complexShiftCuspPullback,
    laurentGerm_eq_of_cutoff_le a hn₀ ha]

/-- The shifted Laurent tail restricted to the upper half-plane. -/
def shiftedLaurentFunction (h : ℝ) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) : ℍ → ℂ :=
  fun τ ↦ shiftedLaurentSum h r n₀ a τ

/-- Evaluation of the restricted shifted sum on the upper half-plane. -/
@[simp] theorem shiftedLaurentFunction_apply (h : ℝ) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) (τ : ℍ) :
    shiftedLaurentFunction h r n₀ a τ = shiftedLaurentSum h r n₀ a τ := (rfl)

/-- Only the coefficients at indices `≥ n₀` enter the restricted shifted Laurent sum. -/
theorem shiftedLaurentFunction_congr (h : ℝ) (r : ℂ) (n₀ : ℤ) {a b : ℤ → ℂ}
    (hab : ∀ j, n₀ ≤ j → a j = b j) :
    shiftedLaurentFunction h r n₀ a = shiftedLaurentFunction h r n₀ b := by
  funext τ
  rw [shiftedLaurentFunction_apply, shiftedLaurentFunction_apply,
    shiftedLaurentSum_congr h r n₀ hab]

/-- Lowering the lower exponent below the support of the coefficients does not change the
restricted shifted Laurent sum. -/
theorem shiftedLaurentFunction_eq_of_cutoff_le (h : ℝ) (r : ℂ) {n₀' n₀ : ℤ} (a : ℤ → ℂ)
    (hn₀ : n₀' ≤ n₀) (ha : ∀ j < n₀, a j = 0) :
    shiftedLaurentFunction h r n₀' a = shiftedLaurentFunction h r n₀ a := by
  funext τ
  rw [shiftedLaurentFunction_apply, shiftedLaurentFunction_apply,
    shiftedLaurentSum_eq_of_cutoff_le h r a hn₀ ha]

/-- The derivative of the `j`-th shifted Laurent term is the term itself multiplied by
`2πi (n₀ + j + r) / h`. -/
theorem hasDerivAt_shiftedLaurentTerm (h : ℝ) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ)
    (j : ℕ) (z : ℂ) :
    HasDerivAt (shiftedLaurentTerm h r n₀ a j)
      (2 * Real.pi * I * (((n₀ + j : ℤ) : ℂ) + r) / (h : ℂ) *
        shiftedLaurentTerm h r n₀ a j z) z := by
  convert (TauCeti.Periodic.hasDerivAt_qParam_mul h (((n₀ + j : ℤ) : ℂ) + r) z).const_mul
    (a (n₀ + j)) using 1
  · rfl
  · rw [shiftedLaurentTerm_def, shiftedLaurentMode_apply]
    ring

/-- Under a summable uniform majorant on an open set, the shifted Laurent sum is
complex-differentiable there. -/
theorem differentiableOn_shiftedLaurentSum_of_summable_norm (h : ℝ) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) {U : Set ℂ} {u : ℕ → ℝ} (hu : Summable u) (hU : IsOpen U)
    (hmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm h r n₀ a j z‖ ≤ u j) :
    DifferentiableOn ℂ (shiftedLaurentSum h r n₀ a) U := by
  apply Complex.differentiableOn_tsum_of_summable_norm hu _ hU hmaj
  exact fun j z _ ↦
    (hasDerivAt_shiftedLaurentTerm h r n₀ a j z).differentiableAt.differentiableWithinAt

/-- Termwise differentiation at a point of an open set with a summable uniform majorant
for the shifted Laurent tail. -/
theorem hasSum_deriv_shiftedLaurentTerm_of_summable_norm (h : ℝ) (r : ℂ) (n₀ : ℤ)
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

/-- At an upper-half-plane point in an open set where the input tail has a summable uniform
majorant, the normalized derivative is the sum obtained by multiplying each coefficient by
`(n + r) / h`. -/
theorem hasSum_normalizedDerivOfComplex_shiftedLaurentFunction (h : ℝ) (r : ℂ) (n₀ : ℤ)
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

end TauCeti
