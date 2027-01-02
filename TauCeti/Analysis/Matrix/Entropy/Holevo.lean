/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
import Mathlib.Data.EReal.BigOperators
import TauCeti.Analysis.Matrix.Entropy.DataProcessing
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# Holevo's bound

An ensemble of quantum states consists of density matrices `ρ a` with probabilities `p a`. Its
*Holevo quantity* is `χ = S(∑ₐ pₐ ρₐ) - ∑ₐ pₐ S(ρₐ)`. When the state is measured, with
positive semidefinite matrices `M b` of sum `1`, the label `a` and the outcome `b` have the joint
law `q a b = pₐ Tr (M_b ρₐ)`. Holevo's bound states that the mutual information of `a` and `b` is
at most `χ`. Since `χ ≤ log d` for states of a `d`-level system, no measurement extracts more
than `log d` nats of information about the label.

The proof uses the unnormalized states `A a = pₐ ρₐ`: the sum of the relative entropies of the
`A a` with respect to `∑ₐ A a` is an entropy difference, and a measurement does not increase any
of them.

## Main results

* `Matrix.sum_relativeEntropy_sum`: `∑ₐ D(Aₐ ‖ ∑ A) = S(∑ₐ Aₐ) - ∑ₐ S(Aₐ)` for positive
  semidefinite `Aₐ`.
* `Matrix.sum_mul_log_div_sum_le`: Holevo's bound for unnormalized states.
* `Matrix.holevo_bound`: **Holevo's bound** for an ensemble `(p, ρ)`.
* `Matrix.vonNeumannEntropy_sum_smul_sub_le_log_card`: the Holevo quantity of an ensemble of
  density matrices is at most `log d`.
* `Matrix.sum_mul_log_div_le_log_card`: so is the mutual information of label and outcome.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Theorem 5.49 (p. 299) and Corollary 5.50 (p. 300).
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {n α β 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype α] [Fintype β] [RCLike 𝕜]

/-- The relative entropies of positive semidefinite matrices `A a` with respect to their sum add up
to an entropy difference: `∑ₐ D(Aₐ ‖ ∑ A) = S(∑ₐ Aₐ) - ∑ₐ S(Aₐ)`. All terms are finite. -/
theorem sum_relativeEntropy_sum {A : α → Matrix n n 𝕜} (hA : ∀ a, (A a).PosSemidef) :
    ∑ a, relativeEntropy (A a) (∑ a', A a') =
      (((∑ a, A a).vonNeumannEntropy - ∑ a, (A a).vonNeumannEntropy : ℝ) : EReal) := by
  classical
  have hker (a : α) :
      LinearMap.ker (∑ a', A a').mulVecLin ≤ LinearMap.ker (A a).mulVecLin := fun v hv ↦ by
    refine (hA a).mulVec_eq_zero_of_posSemidef_sub ?_ hv
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_left]
    exact posSemidef_sum _ fun a' _ ↦ hA a'
  simp only [(hA _).1.relativeEntropy_eq_neg_vonNeumannEntropy_sub (hker _)]
  rw [← EReal.coe_finsetSum, EReal.coe_eq_coe_iff,
    (posSemidef_sum _ fun a _ ↦ hA a).1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    Finset.sum_mul, trace_sum, map_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- **Holevo's bound for unnormalized states.** Let `A a` be positive semidefinite complex
matrices, and let `M b` be positive semidefinite with sum `1`. With the weights
`w a b = Re Tr (M b * A a)`, the sum `∑ₐ ∑_b w a b log (w a b / ∑ₐ' w a' b)` is at most
`S(∑ₐ Aₐ) - ∑ₐ S(Aₐ)`. -/
theorem sum_mul_log_div_sum_le {A : α → Matrix n n ℂ} (hA : ∀ a, (A a).PosSemidef)
    {M : β → Matrix n n ℂ} (hM : ∀ b, (M b).PosSemidef) (hM₁ : ∑ b, M b = 1) :
    ∑ a, ∑ b, (M b * A a).trace.re *
        Real.log ((M b * A a).trace.re / ∑ a', (M b * A a').trace.re) ≤
      (∑ a, A a).vonNeumannEntropy - ∑ a, (A a).vonNeumannEntropy := by
  classical
  have hw (a : α) (b : β) : 0 ≤ (M b * A a).trace := by
    simpa using (hM b).trace_conjTranspose_mul_mul_mul_nonneg (hA a) 1
  have hre (a : α) (b : β) : (M b * A a).trace = ((M b * A a).trace.re : ℂ) :=
    Complex.eq_re_of_ofReal_le (hw a b)
  have hsum (b : β) : (M b * ∑ a, A a).trace = ((∑ a, (M b * A a).trace.re : ℝ) : ℂ) := by
    rw [Matrix.mul_sum, trace_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ ↦ hre a b
  have hsumA : (∑ a, A a).PosSemidef := posSemidef_sum _ fun a _ ↦ hA a
  rw [← EReal.coe_le_coe_iff, ← sum_relativeEntropy_sum hA, EReal.coe_finsetSum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h := (hA a).relativeEntropy_diagonal_trace_mul_le hM hM₁ hsumA
  simp only [hsum] at h
  rw [funext (hre a)] at h
  refine (relativeEntropy_diagonal_ofReal (𝕜 := ℂ) fun b hb ↦ ?_).ge.trans h
  exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ (Complex.nonneg_iff.1 (hw a b)).1).1 hb a
    (Finset.mem_univ a)

/-- **Holevo's bound.** Let `ρ a` be positive semidefinite complex matrices with weights
`p a ≥ 0`, and let `M b` be positive semidefinite with sum `1`. Put `q a b = p a Tr (M b ρ a)`.
Then `∑ₐ ∑_b q a b log (q a b / (p a ∑ₐ' q a' b))` is at most the Holevo quantity
`χ = S(∑ₐ pₐ ρₐ) - ∑ₐ pₐ S(ρₐ)`. For density matrices `ρ a` and a probability vector `p`, the left
side is the mutual information of the label `a` and the measurement outcome `b`. -/
theorem holevo_bound {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) {ρ : α → Matrix n n ℂ}
    (hρ : ∀ a, (ρ a).PosSemidef) {M : β → Matrix n n ℂ} (hM : ∀ b, (M b).PosSemidef)
    (hM₁ : ∑ b, M b = 1) :
    let q : α → β → ℝ := fun a b ↦ p a * (M b * ρ a).trace.re
    ∑ a, ∑ b, q a b * Real.log (q a b / (p a * ∑ a', q a' b)) ≤
      (∑ a, p a • ρ a).vonNeumannEntropy - ∑ a, p a * (ρ a).vonNeumannEntropy := by
  intro q
  have hq (a : α) (b : β) : (M b * p a • ρ a).trace.re = q a b := by
    rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
  have hq₀ (a : α) (b : β) : 0 ≤ q a b :=
    mul_nonneg (hp a) <| (Complex.nonneg_iff.1 <| by
      simpa using (hM b).trace_conjTranspose_mul_mul_mul_nonneg (hρ a) 1).1
  have h := sum_mul_log_div_sum_le (fun a ↦ (hρ a).smul (hp a)) hM hM₁
  simp only [hq, (hρ _).1.vonNeumannEntropy_smul, Finset.sum_add_distrib] at h
  have hrow (a : α) : ∑ b, q a b = p a * (ρ a).trace.re := by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, hM₁, Matrix.one_mul]
  -- dividing the argument of the logarithm by `p a` adds `-p a log (p a) Tr (ρ a)` to the row `a`
  have hlog (a : α) : ∑ b, q a b * Real.log (q a b / (p a * ∑ a', q a' b)) =
      ∑ b, q a b * Real.log (q a b / ∑ a', q a' b) + Real.negMulLog (p a) * (ρ a).trace.re := by
    have hterm (b : β) : q a b * Real.log (q a b / (p a * ∑ a', q a' b)) =
        q a b * Real.log (q a b / ∑ a', q a' b) - Real.log (p a) * q a b := by
      rcases eq_or_ne (q a b) 0 with h0 | h0
      · rw [h0, zero_mul, zero_mul, mul_zero, sub_zero]
      have hw : ∑ a', q a' b ≠ 0 := fun h ↦ h0 <|
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hq₀ a b).1 h a (Finset.mem_univ a)
      have hpa : p a ≠ 0 := left_ne_zero_of_mul h0
      rw [mul_comm (p a), ← div_div, Real.log_div (div_ne_zero h0 hw) hpa]
      ring
    rw [Finset.sum_congr rfl fun b _ ↦ hterm b, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow,
      Real.negMulLog]
    ring
  rw [Finset.sum_congr rfl fun a _ ↦ hlog a, Finset.sum_add_distrib]
  simp only [RCLike.re_eq_complex_re] at h
  linarith

/-- The Holevo quantity `S(∑ₐ pₐ ρₐ) - ∑ₐ pₐ S(ρₐ)` of density matrices `ρ a` with a probability
vector `p` is at most `log d`, where `d` is the size of the matrices. -/
theorem vonNeumannEntropy_sum_smul_sub_le_log_card {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hp₁ : ∑ a, p a = 1) {ρ : α → Matrix n n 𝕜} (hρ : ∀ a, (ρ a).PosSemidef)
    (hρ₁ : ∀ a, (ρ a).trace = 1) :
    (∑ a, p a • ρ a).vonNeumannEntropy - ∑ a, p a * (ρ a).vonNeumannEntropy ≤
      Real.log (Fintype.card n) := by
  have htr : (∑ a, p a • ρ a).trace = 1 := by
    simp only [trace_sum, trace_smul, hρ₁]
    rw [← Finset.sum_smul, hp₁, one_smul]
  have h := (posSemidef_sum _ fun a _ ↦ (hρ a).smul (hp a)).vonNeumannEntropy_le_log_card htr
  have h₀ : 0 ≤ ∑ a, p a * (ρ a).vonNeumannEntropy := Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hp a) ((hρ a).vonNeumannEntropy_nonneg (by simp [hρ₁ a]))
  linarith

/-- A measurement of a `d`-level system extracts at most `log d` nats: for density matrices `ρ a`
with a probability vector `p` and positive semidefinite `M b` with sum `1`, the mutual information
of the label `a` and the outcome `b`, whose joint law is `q a b = p a Tr (M b ρ a)`, is at most
`log d`. -/
theorem sum_mul_log_div_le_log_card {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1)
    {ρ : α → Matrix n n ℂ} (hρ : ∀ a, (ρ a).PosSemidef) (hρ₁ : ∀ a, (ρ a).trace = 1)
    {M : β → Matrix n n ℂ} (hM : ∀ b, (M b).PosSemidef) (hM₁ : ∑ b, M b = 1) :
    let q : α → β → ℝ := fun a b ↦ p a * (M b * ρ a).trace.re
    ∑ a, ∑ b, q a b * Real.log (q a b / (p a * ∑ a', q a' b)) ≤ Real.log (Fintype.card n) :=
  (holevo_bound hp hρ hM hM₁).trans (vonNeumannEntropy_sum_smul_sub_le_log_card hp hp₁ hρ hρ₁)

end Matrix
