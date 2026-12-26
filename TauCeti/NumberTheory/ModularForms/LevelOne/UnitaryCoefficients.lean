/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LucasSequence.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate
import TauCeti.NumberTheory.ModularForms.QExpansion.Scalar

/-!
# Prime Hecke equations and unitary coefficients at level one

For a level-one cusp form with Fourier coefficients `a(n)`, the prime Hecke equations
characterize the simultaneous eigenlines of the operators `Tₚ`. By prime-Hecke separation
(`TauCeti.levelOneNewformBasis_mem_of_forall_prime`), each such line contains a unique
normalized newform. Thus the prime equations determine the action of every `Tₙ`, even
when the given form has not been normalized. The coefficient formula for these operators
is `TauCeti.qExpansion_coeff_heckeTCuspLevelOne`.

The unitary coefficients `λ(n) = (a(n) / a(1)) / n^((k-1)/2)` are independent of the
choice of generator of the line. In this normalization the weight drops out of the Hecke
product formula. In particular, `CuspForm.isHeckeEigensequence_unitaryHeckeCoeff` gives
coprime multiplicativity and the recurrence with second Euler coefficient one via
`TauCeti.IsHeckeEigensequence.apply_mul_of_coprime` and
`TauCeti.IsHeckeEigensequence.apply_prime_pow_add_two`. Along the powers of a prime `p` this
makes `λ(pⁿ)` the shifted Lucas sequence `TauCeti.lucasU (λ(p)) 1 (n + 1)`
(`CuspForm.unitaryHeckeCoeff_prime_pow`).

At level one the nebentypus is trivial, so `HeckeRing.GL2.Newform.conj_eq_self_of_χ_eq_one`
gives reality of the normalized coefficients. Thus the squares in the Rankin–Selberg
series can be read as squared absolute values.
-/

public noncomputable section

open HeckeRing.GL2 TauCeti UpperHalfPlane
open scoped MatrixGroups ModularForm ComplexConjugate

namespace CuspForm

variable {k : ℤ} (f : CuspForm 𝒮ℒ k)

variable (h : ∀ p : Nat.Primes, ∃ a : ℂ, heckeTCuspLevelOne k p.val f = a • f)

/-- The unitary Hecke coefficient of a level-one cusp form. We use the positive
real power of each positive index. At zero, or if `a(1) = 0`, the value is zero. -/
def unitaryHeckeCoeff (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n / (qExpansion 1 f).coeff 1 /
    ((n : ℝ) ^ (((k - 1 : ℤ) : ℝ) / 2) : ℝ)

/-- The coefficient in terms of the period-one Fourier expansion. -/
theorem unitaryHeckeCoeff_def (n : ℕ) :
    f.unitaryHeckeCoeff n = (qExpansion 1 f).coeff n / (qExpansion 1 f).coeff 1 /
      ((n : ℝ) ^ (((k - 1 : ℤ) : ℝ) / 2) : ℝ) := (rfl)

/-- The constant term vanishes in the unitary normalization. -/
@[simp]
theorem unitaryHeckeCoeff_zero : f.unitaryHeckeCoeff 0 = 0 := by
  simp [unitaryHeckeCoeff_def, CuspFormClass.qExpansion_coeff_zero f one_pos
    one_mem_strictPeriods_SL]

/-- If the first coefficient vanishes then every unitary coefficient is zero. -/
@[simp]
theorem unitaryHeckeCoeff_eq_zero_of_coeff_one_eq_zero (h1 : (qExpansion 1 f).coeff 1 = 0)
    (n : ℕ) : f.unitaryHeckeCoeff n = 0 := by
  simp [unitaryHeckeCoeff_def, h1]

/-- The first unitary coefficient is one whenever the normalization is defined. -/
@[simp]
theorem unitaryHeckeCoeff_one (h1 : (qExpansion 1 f).coeff 1 ≠ 0) :
    f.unitaryHeckeCoeff 1 = 1 := by
  simp [unitaryHeckeCoeff_def, h1]

/-- The Fourier coefficients are recovered from the unitary ones as
`a(n) = a(1) n^((k-1)/2) λ(n)` whenever `a(1) ≠ 0`. -/
theorem qExpansion_coeff_eq_mul_unitaryHeckeCoeff (h1 : (qExpansion 1 f).coeff 1 ≠ 0) (n : ℕ) :
    (qExpansion 1 f).coeff n = (qExpansion 1 f).coeff 1 *
      ((n : ℝ) ^ (((k - 1 : ℤ) : ℝ) / 2) : ℝ) * f.unitaryHeckeCoeff n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL]
  have hw : (((n : ℝ) ^ (((k - 1 : ℤ) : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [unitaryHeckeCoeff_def]
  field_simp

/-- Nonzero scalar multiples give the same unitary coefficients. -/
@[simp]
theorem unitaryHeckeCoeff_smul {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    (c • f).unitaryHeckeCoeff n = f.unitaryHeckeCoeff n := by
  simp only [unitaryHeckeCoeff_def, FunLike.coe_smul,
    ModularForm.qExpansion_coeff_smul one_pos one_mem_strictPeriods_SL, mul_div_mul_left _ _ hc]

include h in
/-- The unitary coefficients are real even when the original form has been scaled by
a nonreal scalar. -/
theorem conj_unitaryHeckeCoeff (n : ℕ) : conj (f.unitaryHeckeCoeff n) = f.unitaryHeckeCoeff n := by
  by_cases hf : f = 0
  · rw [f.unitaryHeckeCoeff_eq_zero_of_coeff_one_eq_zero (by simp [hf, qExpansion_zero]), map_zero]
  have h1 := f.qExpansion_coeff_one_ne_zero_of_forall_prime_heckeTCuspLevelOne h hf
  obtain ⟨g, hg, -⟩ := f.existsUnique_inv_smul_eq_levelOneNewformBasis h hf
  rw [← f.unitaryHeckeCoeff_smul (inv_ne_zero h1), hg, unitaryHeckeCoeff_def,
    coe_levelOneNewformBasis_apply, g.qExpansion_coeff_one, div_one, map_div₀,
    Complex.conj_ofReal, ← g.qExpansion_coeff_conj,
    g.conj_eq_self_of_χ_eq_one (Subsingleton.elim _ _)]

include h in
/-- **The unitary Hecke product formula.** Each common divisor contributes with
coefficient one. The identity extends to zero indices by cuspidality. -/
theorem unitaryHeckeCoeff_mul_eq_sum_divisors_gcd (m n : ℕ) :
    f.unitaryHeckeCoeff m * f.unitaryHeckeCoeff n =
      ∑ d ∈ (m.gcd n).divisors, f.unitaryHeckeCoeff (m * n / d ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let : NeZero n := ⟨hn⟩
  have hmn := qExpansion_coeff_heckeTCuspLevelOne k n f m
  rw [f.heckeTCuspLevelOne_eq_div_smul h, FunLike.coe_smul,
    ModularForm.qExpansion_coeff_smul one_pos one_mem_strictPeriods_SL] at hmn
  -- Divide the classical coefficient identity by a(1) and the weight factor at mn.
  let w (j : ℕ) : ℂ := ((j : ℝ) ^ (((k - 1 : ℤ) : ℝ) / 2) : ℝ)
  have hscaled := congrArg (fun z : ℂ ↦ z / (qExpansion 1 f).coeff 1 / (w m * w n)) hmn
  refine Eq.trans ?_ (hscaled.trans ?_)
  · simp only [unitaryHeckeCoeff_def, w, div_eq_mul_inv, mul_inv_rev]
    ring
  simp only [Finset.sum_div, w]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hdm, hdn⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)
  have hd₂ : d ^ 2 ∣ m * n := by simpa only [sq] using Nat.mul_dvd_mul hdm hdn
  -- The factor from d² in the denominator cancels the classical weight d^(k-1).
  rw [unitaryHeckeCoeff_def, Nat.cast_div_charZero hd₂, Nat.cast_mul, Nat.cast_pow,
    Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.sq_rpow_div_two (Nat.cast_nonneg d), Real.rpow_intCast]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

include h in
/-- The unitary coefficients form a normalized Hecke eigensequence with second
Euler coefficient one at every prime. -/
theorem isHeckeEigensequence_unitaryHeckeCoeff (hf : f ≠ 0) :
    IsHeckeEigensequence 1 f.unitaryHeckeCoeff := by
  refine ⟨f.unitaryHeckeCoeff_one
    (f.qExpansion_coeff_one_ne_zero_of_forall_prime_heckeTCuspLevelOne h hf), ?_⟩
  intro p hp m
  rw [mul_comm (f.unitaryHeckeCoeff p), f.unitaryHeckeCoeff_mul_eq_sum_divisors_gcd h,
    mul_comm p m, hp.sum_divisors_gcd m fun _ j ↦ f.unitaryHeckeCoeff j]
  simp

include h in
/-- At a prime square the unitary coefficient is the square of the prime coefficient
minus one, the trace polynomial for the adjoint Euler factor. -/
theorem unitaryHeckeCoeff_prime_sq (hf : f ≠ 0) {p : ℕ} (hp : p.Prime) :
    f.unitaryHeckeCoeff (p ^ 2) = f.unitaryHeckeCoeff p ^ 2 - 1 := by
  have ha := f.isHeckeEigensequence_unitaryHeckeCoeff h hf
  simpa [sq, ha.apply_one] using ha.apply_prime_pow_add_two hp 0

include h in
/-- Along the powers of a prime the unitary coefficients form the shifted Lucas sequence with
parameters `λ(p)` and `1`: `λ(pⁿ) = lucasU (λ(p)) 1 (n + 1)`. -/
theorem unitaryHeckeCoeff_prime_pow (hf : f ≠ 0) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    f.unitaryHeckeCoeff (p ^ n) = lucasU (f.unitaryHeckeCoeff p) 1 (n + 1) := by
  have ha := f.isHeckeEigensequence_unitaryHeckeCoeff h hf
  induction n using Nat.twoStepInduction with
  | zero => simp [ha.apply_one]
  | one => simp [lucasU_two]
  | more n ih₀ ih₁ =>
    rw [ha.apply_prime_pow_add_two hp, ih₀, ih₁, Pi.one_apply, lucasU_add_two _ _ (n + 1)]

end CuspForm
