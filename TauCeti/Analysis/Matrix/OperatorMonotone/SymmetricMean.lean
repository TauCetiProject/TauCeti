/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.OperatorMean
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Matrix.OperatorMonotone.Continuity
import TauCeti.Analysis.Matrix.OperatorMonotone.HalfLine
import TauCeti.Analysis.Matrix.OperatorMonotone.Inverse

/-!
# Symmetric operator means lie between the harmonic and the arithmetic mean

Let `f` be operator monotone on `(0, ∞)` and equal to its transpose, `x * f x⁻¹ = f x` for
`x > 0`. The operator mean `TauCeti.opMean f` is then symmetric on strictly positive arguments
(`TauCeti.opMean_comm`), and it lies between multiples of the harmonic and arithmetic means,

`f 1 • (2 • (a⁻¹ + b⁻¹)⁻¹) ≤ opMean f a b ≤ f 1 • (2⁻¹ • (a + b))`.

For a normalized mean, `f 1 = 1`, the bounds are the harmonic and the arithmetic mean themselves.
Neither nonnegativity nor continuity of `f` is assumed: both follow on `(0, ∞)`. The upper bound
holds for every symmetric concave function on `(0, ∞)`, such as `min 1 x`; operator monotone
functions on `(0, ∞)` are concave there.

Symmetry is needed: `f = 1` gives the left mean `opMean f a b = a`, which for the numbers `a = 1`,
`b = 3` is smaller than the harmonic mean `3 / 2`. Scalar monotonicity is not enough: for the
symmetric monotone functions `min 1 x` and `max 1 x` the scalar means are the minimum, which is
below the harmonic mean, and the maximum, which is above the arithmetic mean.

## Main results

* `TauCeti.IsOperatorMonotoneOn.apply_one_mul_le_of_symm` and
  `ConcaveOn.le_apply_one_mul_of_symm`: the scalar bounds
  `f 1 * (2 * (x / (1 + x))) ≤ f x ≤ f 1 * (2⁻¹ * (1 + x))` for `x > 0`; the upper bound needs
  only concavity of `f`.
* `ConcaveOn.opMean_le_smul_add_of_symm` (for concave `f`) and
  `TauCeti.IsOperatorMonotoneOn.smul_ringInverse_le_opMean_of_symm`: the bounds for the operator
  mean of strictly positive elements of an algebra with a continuous functional calculus.
* `TauCeti.IsOperatorMonotoneOn.harmonic_le_opMean_le_arithmetic`: both bounds for positive
  definite matrices and `f 1 = 1`.

## References

* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Grundlehren der mathematischen
  Wissenschaften 354, Springer (2019), Theorem 37.9, p. 383.
* F. Kubo, T. Ando, *Means of positive linear operators*, Math. Ann. **246** (1980), 205–224.
-/

public section

open Ring Set
open scoped ComplexOrder MatrixOrder

namespace TauCeti

variable {f : ℝ → ℝ}

/-! ### The scalar bounds -/

/-- **The arithmetic bound for a symmetric concave function.** If `f` is concave on `(0, ∞)`
and `x * f x⁻¹ = f x` for `x > 0`, then `f x ≤ f 1 * ((1 + x) / 2)` for `x > 0`. -/
theorem _root_.ConcaveOn.le_apply_one_mul_of_symm (hf : ConcaveOn ℝ (Ioi 0) f)
    (hsymm : ∀ x, 0 < x → x * f x⁻¹ = f x) {x : ℝ} (hx : 0 < x) :
    f x ≤ f 1 * (2⁻¹ * (1 + x)) := by
  -- `1` is the convex combination of `x` and `x⁻¹` with weights `(1 + x)⁻¹` and `(1 + x)⁻¹ * x`.
  have h := hf.2 (mem_Ioi.2 hx) (mem_Ioi.2 (inv_pos.2 hx))
    (by positivity : 0 ≤ (1 + x)⁻¹) (by positivity : 0 ≤ (1 + x)⁻¹ * x) (by field_simp)
  simp only [smul_eq_mul, mul_assoc, hsymm x hx, mul_inv_cancel₀ hx.ne', ← mul_add] at h
  rw [add_comm x 1, inv_mul_cancel₀ (by positivity), inv_mul_le_iff₀ (by positivity)] at h
  linarith

/-- **The harmonic bound for a symmetric operator monotone function.** If `f` is operator
monotone on `(0, ∞)` and `x * f x⁻¹ = f x` for `x > 0`, then `f 1 * (2 x / (1 + x)) ≤ f x` for
`x > 0`. -/
theorem IsOperatorMonotoneOn.apply_one_mul_le_of_symm (hf : IsOperatorMonotoneOn f (Ioi 0))
    (hsymm : ∀ x, 0 < x → x * f x⁻¹ = f x) {x : ℝ} (hx : 0 < x) :
    f 1 * (2 * (x / (1 + x))) ≤ f x := by
  -- Symmetry and monotonicity make `f` nonnegative: `f y ≤ f y⁻¹ = y⁻¹ * f y` for `y < 1`.
  have hnonneg : ∀ y, 0 < y → 0 ≤ f y := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := exists_between (lt_min hy one_pos)
    obtain ⟨hzy, hz1⟩ := lt_min_iff.1 hzy
    have h1 := hf.monotoneOn hz (inv_pos.2 hz) (hz1.trans (one_lt_inv₀ hz |>.2 hz1)).le
    rw [← hsymm z hz] at h1
    have h2 : 0 ≤ f z⁻¹ := by nlinarith
    exact (hsymm z hz ▸ mul_nonneg hz.le h2).trans (hf.monotoneOn hz hy hzy.le)
  rcases (hnonneg 1 one_pos).eq_or_lt with h1 | h1
  · simpa [← h1] using hnonneg x hx
  have hpos : ∀ y ∈ Ioi (0 : ℝ), 0 < f y := fun y hy ↦ by
    rcases le_total 1 y with hy1 | hy1
    · exact h1.trans_le (hf.monotoneOn one_pos hy hy1)
    · rw [← hsymm y hy]
      exact mul_pos hy <| h1.trans_le <|
        hf.monotoneOn one_pos (inv_pos.2 hy) (one_le_inv₀ hy |>.2 hy1)
  -- The arithmetic bound for the symmetric operator monotone function `y ↦ (f y⁻¹)⁻¹` at `x⁻¹`.
  have hg : IsOperatorMonotoneOn (fun y ↦ (f y⁻¹)⁻¹) (Ioi 0) :=
    (hf.inv_comp_inv subset_rfl hpos).mono fun y hy ↦ inv_pos.2 hy
  have h := ((hg.isOperatorConcaveOn (IsUpperSet.Ioi 0)).concaveOn
    (convex_Ioi 0)).le_apply_one_mul_of_symm (fun y hy ↦ by
    rw [inv_inv, ← hsymm y hy, mul_inv, mul_inv_cancel_left₀ hy.ne']) (inv_pos.2 hx)
  simp only [inv_inv, inv_one] at h
  calc f 1 * (2 * (x / (1 + x))) = ((f 1)⁻¹ * (2⁻¹ * (1 + x⁻¹)))⁻¹ := by field_simp; ring
    _ ≤ f x := inv_le_of_inv_le₀ (hpos x hx) h

/-! ### The operator bounds -/

section OperatorMean

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [IsSemitopologicalRing A] [T2Space A] {a b : A}

/-- **A symmetric mean is at most the arithmetic mean**, up to the factor `f 1`: for `f` concave
on `(0, ∞)` with `x * f x⁻¹ = f x` for `x > 0`, and strictly positive `a` and `b`,
`opMean f a b ≤ f 1 • ((a + b) / 2)`. Operator monotone functions on `(0, ∞)` are concave there. -/
theorem _root_.ConcaveOn.opMean_le_smul_add_of_symm (hf : ConcaveOn ℝ (Ioi 0) f)
    (hsymm : ∀ x, 0 < x → x * f x⁻¹ = f x) (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) : opMean f a b ≤ f 1 • ((2⁻¹ : ℝ) • (a + b)) := by
  have h : opMean (fun x ↦ f 1 * (2⁻¹ * (1 + x))) a b = f 1 • ((2⁻¹ : ℝ) • (a + b)) := by
    rw [opMean_const_mul, opMean_const_mul]
    simpa using congr(f 1 • (2⁻¹ : ℝ) • $(opMean_const_add_mul 1 1 ha hb.isSelfAdjoint))
  rw [← h]
  exact opMean_le_opMean_of_isStrictlyPositive (fun _ ↦ hf.le_apply_one_mul_of_symm hsymm)
    (hf.continuousOn isOpen_Ioi) (by fun_prop) ha hb

/-- **A symmetric mean is at least the harmonic mean**, up to the factor `f 1`: for `f` operator
monotone on `(0, ∞)` with `x * f x⁻¹ = f x` for `x > 0`, and strictly positive `a` and `b`,
`f 1 • (2 • (a⁻¹ + b⁻¹)⁻¹) ≤ opMean f a b`. -/
theorem IsOperatorMonotoneOn.smul_ringInverse_le_opMean_of_symm
    (hf : IsOperatorMonotoneOn f (Ioi 0)) (hsymm : ∀ x, 0 < x → x * f x⁻¹ = f x)
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    f 1 • ((2 : ℝ) • (a⁻¹ʳ + b⁻¹ʳ)⁻¹ʳ) ≤ opMean f a b := by
  rw [← opMean_div_one_add ha hb, ← opMean_const_mul, ← opMean_const_mul]
  exact opMean_le_opMean_of_isStrictlyPositive (fun _ ↦ hf.apply_one_mul_le_of_symm hsymm)
    (continuousOn_const.mul (continuousOn_const.mul (continuousOn_id.div (by fun_prop)
      fun _ hx ↦ (add_pos one_pos hx).ne')))
    ((hf.isMatrixMonotoneOn 2).continuousOn le_rfl isOpen_Ioi) ha hb

end OperatorMean

/-- **A symmetric mean lies between the harmonic and the arithmetic mean.** Let `f` be operator
monotone on `(0, ∞)` with `f 1 = 1` and `x * f x⁻¹ = f x` for `x > 0`. For positive definite real
or complex matrices `A` and `B`, `2 (A⁻¹ + B⁻¹)⁻¹ ≤ opMean f A B ≤ (A + B) / 2`. -/
theorem IsOperatorMonotoneOn.harmonic_le_opMean_le_arithmetic
    (hf : IsOperatorMonotoneOn f (Ioi 0)) (hf1 : f 1 = 1)
    (hsymm : ∀ x, 0 < x → x * f x⁻¹ = f x) {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (2 : ℝ) • (A⁻¹ + B⁻¹)⁻¹ ≤ opMean f A B ∧ opMean f A B ≤ (2⁻¹ : ℝ) • (A + B) := by
  have hl := hf.smul_ringInverse_le_opMean_of_symm hsymm hA.isStrictlyPositive hB.isStrictlyPositive
  have hu := ((hf.isOperatorConcaveOn (IsUpperSet.Ioi 0)).concaveOn
    (convex_Ioi 0)).opMean_le_smul_add_of_symm hsymm hA.isStrictlyPositive hB.isStrictlyPositive
  rw [hf1, one_smul] at hl hu
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact ⟨hl, hu⟩

end TauCeti
