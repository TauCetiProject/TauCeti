/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import TauCeti.Analysis.CStarAlgebra.Spectrum.Basic

/-!
# Powers and exponentials of normal elements

In a C⋆-algebra the norm of a normal element is its spectral radius, so the norms of its powers
and of its exponentials are controlled by its spectrum alone. For normal matrices with the
spectral norm (`open scoped Matrix.Norms.L2Operator`, which makes square complex matrices a
C⋆-algebra) these are the stability criteria for normal step matrices: von Neumann's condition
`ρ(B) ≤ 1 + Kτ` bounds every power `Bᵏ` with `kτ ≤ T` by `e^{KT}`, and a bound `Re λ ≤ η` on the
eigenvalues of a normal `P` bounds `e^{tP}` by `e^{ηt}` for `t ≥ 0`.

## Main results

* `eNorm_pow_eq_spectralRadius_pow`: in a nontrivial C⋆-algebra, `‖aᵏ‖ₑ = ρ(a)ᵏ` for normal `a`
  and every `k`; in the zero algebra this fails at `k = 0`, where `‖a⁰‖ₑ = 0` and `ρ(a)⁰ = 1`.
* `norm_pow_le_exp_of_spectralRadius_le`: if `a` is normal, `K ≥ 0`, `ρ(a) ≤ 1 + Kτ` and
  `kτ ≤ T`, then `‖aᵏ‖ ≤ e^{KT}`.
* `norm_exp_le_of_isStarNormal`: if `a` is normal and every point of its spectrum has real part at
  most `η`, then `‖exp (t • a)‖ ≤ e^{ηt}` for `t ≥ 0`.

## References

* A. Iserles, *A First Course in the Numerical Analysis of Differential Equations*, 2nd ed.,
  Cambridge University Press, 2008, Theorem 16.7, p. 368, and Theorem 16.8, p. 370.
* B. Gustafsson, H.-O. Kreiss and J. Oliger, *Time-Dependent Problems and Difference Methods*,
  2nd ed., Wiley, 2013, Theorem 4.2.7 and Corollary 4.2.1, p. 135.
* W. Hundsdorfer and J. Verwer, *Numerical Solution of Time-Dependent
  Advection-Diffusion-Reaction Equations*, Springer, 2003, (2.24), p. 32.
-/

public section

open NormedSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {A : Type*} [CStarAlgebra A]

/-- In a nontrivial C⋆-algebra the norm of every power of a normal element is the power of its
spectral radius. Nontriviality is needed only for `k = 0`. -/
theorem eNorm_pow_eq_spectralRadius_pow [Nontrivial A] {a : A} [IsStarNormal a] (k : ℕ) :
    ‖a ^ k‖ₑ = spectralRadius ℂ a ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [IsStarNormal.spectralRadius_eq_eNorm]
  simpa only [ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)] using
    congrArg ENNReal.ofReal (CFC.norm_pow ℂ a k hk)

/-- **Von Neumann's condition is sufficient for normal elements**: if `a` is normal and
`ρ(a) ≤ 1 + Kτ` with `K ≥ 0`, then `‖aᵏ‖ ≤ e^{KT}` whenever `kτ ≤ T`. -/
theorem norm_pow_le_exp_of_spectralRadius_le {a : A} [IsStarNormal a] {K τ T : ℝ} (hK : 0 ≤ K)
    (hρ : spectralRadius ℂ a ≤ ENNReal.ofReal (1 + K * τ)) {k : ℕ} (hk : k * τ ≤ T) :
    ‖a ^ k‖ ≤ Real.exp (K * T) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain _ | _ := subsingleton_or_nontrivial A
    · simp [Subsingleton.elim (1 : A) 0, Real.exp_nonneg]
    · simpa using mul_nonneg hK (by simpa using hk)
  have ha : ‖a‖ ≤ Real.exp (K * τ) := by
    rw [IsStarNormal.spectralRadius_eq_eNorm, ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff'] at hρ
    rcases hρ with h | h
    · linarith [Real.add_one_le_exp (K * τ)]
    · linarith [Real.exp_pos (K * τ)]
  calc ‖a ^ k‖ = ‖a‖ ^ k := CFC.norm_pow ℂ a k hk0
    _ ≤ Real.exp (K * τ) ^ k := by gcongr
    _ = Real.exp (K * (k * τ)) := by rw [← Real.exp_natCast_mul, mul_left_comm]
    _ ≤ Real.exp (K * T) := by gcongr

/-- **Semi-discrete stability of normal elements**: if `a` is normal and every point of its
spectrum has real part at most `η`, then `‖exp (t • a)‖ ≤ e^{ηt}` for `t ≥ 0`. -/
theorem norm_exp_le_of_isStarNormal {a : A} [IsStarNormal a] {η : ℝ}
    (hη : ∀ z ∈ spectrum ℂ a, z.re ≤ η) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t : ℂ) • a)‖ ≤ Real.exp (η * t) := by
  rw [← CFC.complex_exp_eq_normedSpace_exp, ← cfc_comp_smul (t : ℂ) Complex.exp a]
  refine norm_cfc_le (Real.exp_nonneg _) fun z hz => ?_
  rw [Complex.norm_exp, smul_eq_mul, Complex.re_ofReal_mul, mul_comm η]
  gcongr
  exact hη z hz

end TauCeti
