/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Topology.Algebra.Star.RealModule

/-!
# The first-order product formula with commutator scaling

For skew-adjoint elements `a`, `b` of a complete normed real algebra that is a C⋆-ring, the
one-parameter groups `t ↦ exp (t a)` and `t ↦ exp (t b)` are unitary, and splitting the
exponential of the sum into a product of the two exponentials costs at most

`‖exp (t (a + b)) - exp (t a) exp (t b)‖ ≤ (t² / 2) ‖a b - b a‖`

for every real `t`. For self-adjoint `A`, `B` in a complex C⋆-algebra (Hermitian matrices with the
Euclidean operator norm, for instance), taking `a = -iA` and `b = -iB` gives the same bound for
`exp (-it (A + B)) - exp (-itA) exp (-itB)`. The error vanishes when `a` and `b` commute, and it
is small when the time step is small: this is the estimate that turns a product of short
evolutions under two Hamiltonians into an approximation of the evolution under their sum.

The proof compares `exp (t (a + b))` with the product along the path
`s ↦ exp ((t - s) (a + b)) exp (s a) exp (s b)`, whose derivative is
`exp ((t - s) (a + b)) (exp (s a) b - b exp (s a)) exp (s b)`; the commutator of the unitary
`exp (s a)` with `b` has norm at most `|s| ‖a b - b a‖`, because the conjugate
`exp (s a) b exp (-s a)` moves away from `b` at speed `‖a b - b a‖`.

## Main declarations

* `TauCeti.norm_exp_smul_mul_sub_mul_exp_smul_le`: `‖exp (s a) b - b exp (s a)‖ ≤ |s| ‖a b - b a‖`
  for skew-adjoint `a`.
* `TauCeti.norm_exp_smul_add_sub_exp_smul_mul_exp_smul_le`: the product formula for skew-adjoint
  `a`, `b`.
* `TauCeti.norm_exp_add_sub_exp_mul_exp_le`: the product formula
  `‖exp (-it (A + B)) - exp (-itA) exp (-itB)‖ ≤ (t² / 2) ‖A B - B A‖` for self-adjoint `A`, `B`.

## References

* A. M. Childs, Y. Su, M. C. Tran, N. Wiebe and S. Zhu, *Theory of Trotter error with commutator
  scaling*, Phys. Rev. X **11** (2021), 011020, arXiv:1912.08854, Section 5.1, equation (143)
  and Proposition 15.
-/

public section

open NormedSpace Set

namespace TauCeti

section Real

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [CStarRing A]

attribute [local instance] TauCeti.normedAlgebraRatOfReal ContinuousStar.starModule_real

/-- **The commutator with a unitary one-parameter group.** For a skew-adjoint `a` and any `b`, the
commutator of the unitary `exp (s a)` with `b` has norm at most `|s| ‖a b - b a‖`. -/
theorem norm_exp_smul_mul_sub_mul_exp_smul_le {a : A} (ha : a ∈ skewAdjoint A) (b : A) (s : ℝ) :
    ‖exp (s • a) * b - b * exp (s • a)‖ ≤ |s| * ‖a * b - b * a‖ := by
  -- The conjugate `G r = exp (r a) b exp (-r a)` has derivative `exp (r a) (a b - b a) exp (-r a)`,
  -- whose norm is `‖a b - b a‖`.
  set G : ℝ → A := fun r ↦ exp (r • a) * b * exp (r • -a) with hGdef
  have hG (r : ℝ) : HasDerivAt G (exp (r • a) * (a * b - b * a) * exp (r • -a)) r :=
    (((hasDerivAt_exp_smul_const (𝕂 := ℝ) a r).mul_const b).mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-a) r)).congr_deriv (by noncomm_ring)
  have hbound (r : ℝ) : ‖exp (r • a) * (a * b - b * a) * exp (r • -a)‖ = ‖a * b - b * a‖ := by
    rw [CStarRing.norm_mul_mem_unitary _
        (exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem r (neg_mem ha))),
      CStarRing.norm_mem_unitary_mul _
        (exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem r ha))]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ ↦ (hG r).hasDerivWithinAt) (fun r _ ↦ (hbound r).le) convex_univ (mem_univ 0)
    (mem_univ s)
  -- Multiplying `G s - G 0` on the right by the unitary `exp (s a)` gives the commutator.
  have hinv : exp (s • -a) * exp (s • a) = 1 := by
    rw [← exp_add_of_commute ((Commute.refl a).neg_left.smul_left s |>.smul_right s), smul_neg,
      neg_add_cancel, exp_zero]
  have hcomm : exp (s • a) * b - b * exp (s • a) = (G s - G 0) * exp (s • a) := by
    simp only [hGdef, zero_smul, exp_zero, one_mul, mul_one, sub_mul, mul_assoc, hinv]
  rw [hcomm, CStarRing.norm_mul_mem_unitary _
    (exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem s ha)), mul_comm]
  simpa [Real.norm_eq_abs] using hmv

/-- **The first-order product formula with commutator scaling**, for skew-adjoint elements of a
C⋆-ring: `‖exp (t (a + b)) - exp (t a) exp (t b)‖ ≤ (t² / 2) ‖a b - b a‖` for every real `t`. -/
theorem norm_exp_smul_add_sub_exp_smul_mul_exp_smul_le {a b : A} (ha : a ∈ skewAdjoint A)
    (hb : b ∈ skewAdjoint A) (t : ℝ) :
    ‖exp (t • (a + b)) - exp (t • a) * exp (t • b)‖ ≤ t ^ 2 / 2 * ‖a * b - b * a‖ := by
  -- Negative times reduce to positive times for `-a` and `-b`.
  wlog ht : 0 ≤ t generalizing a b t
  · simpa [smul_add, neg_mul_neg] using this (neg_mem ha) (neg_mem hb) (-t) (by linarith)
  -- Along `F s = exp ((t - s) (a + b)) exp (s a) exp (s b)` the derivative is a commutator term.
  set F : ℝ → A := fun s ↦ exp ((t - s) • (a + b)) * exp (s • a) * exp (s • b) with hFdef
  have hF (s : ℝ) : HasDerivAt F
      (exp ((t - s) • (a + b)) * (exp (s • a) * b - b * exp (s • a)) * exp (s • b)) s :=
    ((((hasDerivAt_exp_smul_const (𝕂 := ℝ) (a + b) (t - s)).comp_const_sub t s).fun_mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) a s)).fun_mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) b s)).congr_deriv (by noncomm_ring)
  have hbound {s : ℝ} (hs : s ∈ Ico 0 t) :
      ‖exp ((t - s) • (a + b)) * (exp (s • a) * b - b * exp (s • a)) * exp (s • b)‖ ≤
        s * ‖a * b - b * a‖ := by
    rw [CStarRing.norm_mul_mem_unitary _
        (exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem s hb)),
      CStarRing.norm_mem_unitary_mul _
        (exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem _ (add_mem ha hb)))]
    simpa [abs_of_nonneg hs.1] using norm_exp_smul_mul_sub_mul_exp_smul_le ha b s
  -- Compare `F s - F 0` with the boundary function `s² / 2 ‖a b - b a‖`.
  have hB (s : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 * ‖a * b - b * a‖)
      (s * ‖a * b - b * a‖) s := by
    simpa using ((hasDerivAt_pow 2 s).div_const 2).mul_const ‖a * b - b * a‖
  have hcmp := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun s ↦ F s - F 0)
    (fun s _ ↦ ((hF s).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun s _ ↦ ((hF s).sub_const (F 0)).hasDerivWithinAt) (by simp) hB
    (fun s hs ↦ hbound hs) (right_mem_Icc.2 ht)
  rw [norm_sub_rev]
  simpa [hFdef] using hcmp

end Real

section Complex

open Complex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A]
  [CStarRing A] [StarModule ℂ A]

/-- **The first-order product formula with commutator scaling**, for self-adjoint elements `a`,
`b` of a complex C⋆-algebra (for instance Hermitian matrices with the Euclidean operator norm):
`‖exp (-it (a + b)) - exp (-ita) exp (-itb)‖ ≤ (t² / 2) ‖a b - b a‖` for every real `t`. -/
theorem norm_exp_add_sub_exp_mul_exp_le {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (t : ℝ) :
    ‖exp ((-(t * I) : ℂ) • (a + b)) - exp ((-(t * I) : ℂ) • a) * exp ((-(t * I) : ℂ) • b)‖ ≤
      t ^ 2 / 2 * ‖a * b - b * a‖ := by
  have hI : -I ∈ skewAdjoint ℂ := by simp [skewAdjoint.mem_iff]
  have hsmul (x : A) : (-(t * I) : ℂ) • x = t • ((-I) • x) := by
    rw [← Complex.coe_smul, smul_smul]
    ring_nf
  have h := norm_exp_smul_add_sub_exp_smul_mul_exp_smul_le (ha.smul_mem_skewAdjoint hI)
    (hb.smul_mem_skewAdjoint hI) t
  rw [← smul_add, ← hsmul, ← hsmul, ← hsmul] at h
  simpa [smul_mul_smul_comm, ← mul_sub, ← smul_sub, norm_smul] using h

end Complex

end TauCeti
