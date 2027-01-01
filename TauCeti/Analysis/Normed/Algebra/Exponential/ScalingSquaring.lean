/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.Algebra.Ring.Invertible
import TauCeti.Analysis.Normed.Algebra.Logarithm.SpectralRadius

/-!
# Padé approximants of the exponential and scaling and squaring

The scaling and squaring method computes `e^A` as `r_m(2⁻ˢ A)^(2ˢ)`, where
`r_m = q_mm⁻¹ p_mm` is the diagonal Padé approximant of the exponential (`TauCeti.padeNum`,
`TauCeti.padeDen`) and `s` is chosen so that `2⁻ˢ A` is small. This file evaluates `r_m` in a
`ℂ`-algebra and proves that, in a complex Banach algebra, the method is exact for a perturbed
argument: the computed `r_m(2⁻ˢ A)^(2ˢ)` is `e^(A + ΔA)` for an explicit `ΔA` commuting with `A`.
This is the first half of the backward error analysis of the method, whose second half bounds
`‖ΔA‖ / ‖A‖`.

## Main definitions

* `TauCeti.padeApprox m X`: `r_m(X) = q_mm(X)⁻¹ p_mm(X)`, with `Ring.inverse`, so the junk value
  `0` when `q_mm(X)` is not invertible.

## Main results

* `TauCeti.isUnit_aeval_padeDen_of_lt_padeRadius`: the denominator is invertible when the
  spectral radius is smaller than the distance to the nearest pole.
* `TauCeti.aeval_padeDen_mul_padeApprox`: `q_mm(X) r_m(X) = p_mm(X)` when `q_mm(X)` is
  invertible.
* `Commute.padeApprox_right`: an element commuting with `X` commutes with `r_m(X)`.
* `TauCeti.padeApprox_pow_eq_exp`: **exactness for a perturbed argument.** Put `X = 2⁻ˢ A` and
  `G = e^{-X} r_m(X) - 1`. If `ρ(G) < 1`, then `r_m(X)^(2ˢ) = e^(A + ΔA)` with
  `ΔA = 2ˢ log(1 + G)`, and `ΔA` commutes with `A`.

## Implementation notes

The logarithm is Mathlib's `NormedSpace.log`, so `log(1 + G)` is written `log (e^{-X} r_m(X))`.
As printed, [HA, Lemma 5.1] puts `A` itself in `Ω_m` and omits the factor `2ˢ` in `ΔA`; the
condition is on `2⁻ˢ A`, and the factor is needed. The source's second condition `ρ(X) < ν_m` on
the poles of `r_m` is dropped: if `q_mm(X)` is not invertible then `r_m(X) = 0`, so `G = -1` and
`ρ(G) = 1` in a nonzero algebra.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Thm. 10.19, p. 242,
  and (10.29)–(10.31), p. 243.
* [HA] N. J. Higham and A. H. Al-Mohy, *Computing matrix functions*, Acta Numerica 19 (2010),
  159–208, Lemma 5.1 and (5.4), p. 177.
-/

public section

noncomputable section

open Polynomial NormedSpace

namespace TauCeti

section Algebra

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]

/-- The diagonal Padé approximant `r_m(X) = q_mm(X)⁻¹ p_mm(X)` of the exponential at an element
`X` of a `ℂ`-algebra. When `q_mm(X)` is not invertible, `Ring.inverse` gives the junk value `0`. -/
def padeApprox (m : ℕ) (X : 𝔸) : 𝔸 :=
  Ring.inverse (aeval X (padeDen m m)) * aeval X (padeNum m m)

/-- The defining formula of `padeApprox`. -/
theorem padeApprox_def (m : ℕ) (X : 𝔸) :
    padeApprox m X = Ring.inverse (aeval X (padeDen m m)) * aeval X (padeNum m m) := (rfl)

/-- Inside the first pole the Padé denominator is invertible in any complex algebra. -/
theorem isUnit_aeval_padeDen_of_lt_padeRadius
    {m : ℕ} {x : 𝔸} (h : spectralRadius ℂ x < padeRadius m) :
    IsUnit (aeval x (padeDen m m)) := by
  apply (isUnit_aeval_iff_forall_mem_spectrum (padeDen_ne_zero m m)).mpr
  intro z hz he
  exact hz (spectrum.mem_resolventSet_of_spectralRadius_lt
    (h.trans_le (padeRadius_le_eNorm_of_eval_padeDen_eq_zero he)))

/-- When `q_mm(X)` is invertible, `q_mm(X) r_m(X) = p_mm(X)`. -/
theorem aeval_padeDen_mul_padeApprox {m : ℕ} {X : 𝔸} (h : IsUnit (aeval X (padeDen m m))) :
    aeval X (padeDen m m) * padeApprox m X = aeval X (padeNum m m) := by
  rw [padeApprox_def, Ring.mul_inverse_cancel_left _ _ h]

/-- When `q_mm(X)` is not invertible, `r_m(X)` is the junk value `0`. -/
theorem padeApprox_of_not_isUnit {m : ℕ} {X : 𝔸} (h : ¬IsUnit (aeval X (padeDen m m))) :
    padeApprox m X = 0 := by
  rw [padeApprox_def, Ring.inverse_non_unit _ h, zero_mul]

/-- `r_m(0) = 1`. -/
@[simp]
theorem padeApprox_zero (m : ℕ) : padeApprox m (0 : 𝔸) = 1 := by
  simp [padeApprox_def, ← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero]

/-- An element commuting with `X` commutes with `r_m(X)`. -/
theorem _root_.Commute.padeApprox_right {Y X : 𝔸} (h : Commute Y X) (m : ℕ) :
    Commute Y (padeApprox m X) := by
  have hc (p : ℂ[X]) : Commute Y (aeval X p) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℂ _) h
  exact (hc _).ringInverse_right.mul_right (hc _)

end Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- **Scaling and squaring is exact for a perturbed argument.** Put `X = 2⁻ˢ A` and
`G = e^{-X} r_m(X) - 1`. If `ρ(G) < 1`, then `r_m(X)^(2ˢ) = e^(A + ΔA)` with
`ΔA = 2ˢ log(1 + G) = 2ˢ log(e^{-X} r_m(X))`, and `ΔA` commutes with `A`.
This is Higham and Al-Mohy, Acta Numerica 19 (2010), Lemma 5.1 and (5.4), p. 177, with the
corrections described in the implementation notes. -/
theorem padeApprox_pow_eq_exp (m s : ℕ) (A : 𝔸)
    (h : spectralRadius ℂ
      (exp (-(((2 : ℂ) ^ s)⁻¹ • A)) * padeApprox m (((2 : ℂ) ^ s)⁻¹ • A) - 1) < 1) :
    padeApprox m (((2 : ℂ) ^ s)⁻¹ • A) ^ 2 ^ s =
        exp (A + (2 : ℂ) ^ s •
          log (exp (-(((2 : ℂ) ^ s)⁻¹ • A)) * padeApprox m (((2 : ℂ) ^ s)⁻¹ • A))) ∧
      Commute A ((2 : ℂ) ^ s •
        log (exp (-(((2 : ℂ) ^ s)⁻¹ • A)) * padeApprox m (((2 : ℂ) ^ s)⁻¹ • A))) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ _
  set X := ((2 : ℂ) ^ s)⁻¹ • A
  set L := log (exp (-X) * padeApprox m X)
  have h2 : (2 : ℂ) ^ s ≠ 0 := pow_ne_zero _ two_ne_zero
  have hA : A = (2 : ℂ) ^ s • X := (smul_inv_smul₀ h2 A).symm
  have hXr : Commute X (padeApprox m X) := (Commute.refl X).padeApprox_right m
  have hXL : Commute X L := ((Commute.refl X).neg_right.exp_right.mul_right hXr).log_right
  rw [spectralRadius_eq_gelfandRadius, ENNReal.ofReal_lt_one] at h
  refine ⟨?_, ?_⟩
  · rw [← hXr.exp_add_log_exp_neg_mul h, ← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow,
      Nat.cast_ofNat, smul_add, ← hA]
  · rw [hA]
    exact (hXL.smul_left _).smul_right _

end TauCeti
