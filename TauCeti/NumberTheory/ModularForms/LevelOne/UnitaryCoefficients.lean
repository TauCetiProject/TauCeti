/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.HeckeEigensequence
public import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate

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
`TauCeti.IsHeckeEigensequence.apply_prime_pow_add_two`.

At level one the nebentypus is trivial, so `HeckeRing.GL2.Newform.conj_eq_self_of_χ_eq_one`
gives reality of the normalized coefficients. Thus the squares in the Rankin–Selberg
series can be read as squared absolute values.
-/

public noncomputable section

open HeckeRing.GL2 TauCeti UpperHalfPlane
open scoped MatrixGroups ModularForm ComplexConjugate

namespace CuspForm

variable {k : ℤ} (f : CuspForm 𝒮ℒ k)

/-- The coefficient of `Tₚ f` at any index, including the constant term. -/
theorem qExpansion_coeff_heckeTCuspLevelOne_prime (p : Nat.Primes) (m : ℕ) :
    (qExpansion 1 (heckeTCuspLevelOne k p.val f)).coeff m =
      (qExpansion 1 f).coeff (m * p.val) +
        if p.val ∣ m then (p.val : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (m / p.val)
        else 0 := by
  rw [qExpansion_coeff_heckeTCuspLevelOne,
    ← Nat.divisors_filter_dvd_of_dvd p.property.ne_zero (Nat.gcd_dvd_right m p.val),
    Finset.sum_filter, p.property.sum_divisors, add_comm]
  simp [Nat.dvd_gcd_iff, sq, Nat.mul_div_mul_right _ _ p.property.pos]

/-- The eigenvector equation for one prime is equivalent to the prime equations
on the Fourier coefficients, with the same scalar. -/
theorem heckeTCuspLevelOne_prime_eq_smul_iff (p : Nat.Primes) (a : ℂ) :
    heckeTCuspLevelOne k p.val f = a • f ↔
      ∀ m : ℕ, a * (qExpansion 1 f).coeff m = (qExpansion 1 f).coeff (m * p.val) +
        if p.val ∣ m then (p.val : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (m / p.val)
        else 0 := by
  rw [eq_comm, ← (qExpansion_injective one_pos one_mem_strictPeriods_SL).eq_iff,
    PowerSeries.ext_iff]
  simp only [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_smul, smul_eq_mul, qExpansion_coeff_heckeTCuspLevelOne_prime]

/-- For an eigenvector of `Tₙ` with nonzero first coefficient, the eigenvalue is
the ratio of its `n`-th and first Fourier coefficients. -/
theorem eq_div_of_heckeTCuspLevelOne_eq_smul {n : ℕ} [NeZero n] {a : ℂ}
    (h1 : (qExpansion 1 f).coeff 1 ≠ 0) (ha : heckeTCuspLevelOne k n f = a • f) :
    a = (qExpansion 1 f).coeff n / (qExpansion 1 f).coeff 1 := by
  rw [eq_div_iff h1, ← qExpansion_coeff_one_heckeTCuspLevelOne k n f, ha]
  simp only [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_smul, smul_eq_mul]

variable (h : ∀ p : Nat.Primes, ∃ a : ℂ, heckeTCuspLevelOne k p.val f = a • f)

include h in
/-- A nonzero simultaneous eigenvector for the prime operators becomes a unique
level-one newform on dividing by its first coefficient. -/
theorem existsUnique_inv_smul_eq_levelOneNewformBasis (hf : f ≠ 0) :
    ∃! g : Newform 1 k, ((qExpansion 1 f).coeff 1)⁻¹ • f = levelOneNewformBasis k g := by
  have hstable : ∀ p : Nat.Primes, ∀ F ∈ ℂ ∙ f, heckeTCuspLevelOne k p.val F ∈ ℂ ∙ f := by
    intro p F hF
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hF
    obtain ⟨a, ha⟩ := h p
    rw [map_smul, ha, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp
    ((map_ne_zero_iff _ (levelOneNewformBasis k).repr.injective).mpr hf)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (levelOneNewformBasis_mem_of_forall_prime hstable (Submodule.mem_span_singleton_self f) hg)
  have h1 := congrArg (qExpansionCoeffₗ one_pos one_mem_strictPeriods_SL k 1) hc
  simp only [map_smul, smul_eq_mul, qExpansionCoeffₗ_apply, coe_levelOneNewformBasis_apply,
    g.qExpansion_coeff_one] at h1
  have hc' : c = ((qExpansion 1 f).coeff 1)⁻¹ := eq_inv_of_mul_eq_one_left h1
  rw [hc'] at hc
  exact ⟨g, hc, fun g' hg' ↦ (levelOneNewformBasis k).injective (hg'.symm.trans hc)⟩

include h in
/-- The first coefficient of a nonzero simultaneous prime eigenvector cannot vanish. -/
theorem qExpansion_coeff_one_ne_zero_of_forall_prime_heckeTCuspLevelOne (hf : f ≠ 0) :
    (qExpansion 1 f).coeff 1 ≠ 0 := by
  obtain ⟨g, hg, -⟩ := f.existsUnique_inv_smul_eq_levelOneNewformBasis h hf
  intro h0
  rw [h0, inv_zero, zero_smul] at hg
  exact (levelOneNewformBasis k).ne_zero g hg.symm

include h in
/-- The prime equations determine the action of every positive-index Hecke operator,
with eigenvalue `a(n) / a(1)` for a nonzero form. The identity also holds for `f = 0`. -/
theorem heckeTCuspLevelOne_eq_div_smul (n : ℕ) [NeZero n] :
    heckeTCuspLevelOne k n f =
      ((qExpansion 1 f).coeff n / (qExpansion 1 f).coeff 1) • f := by
  by_cases hf : f = 0
  · simp [hf]
  have h1 := f.qExpansion_coeff_one_ne_zero_of_forall_prime_heckeTCuspLevelOne h hf
  obtain ⟨g, hg, -⟩ := f.existsUnique_inv_smul_eq_levelOneNewformBasis h hf
  have hT : heckeTCuspLevelOne k n f = (qExpansion 1 g.toCuspForm).coeff n • f := by
    rw [← smul_right_inj (inv_ne_zero h1), ← map_smul, smul_comm, hg,
      heckeTCuspLevelOne_levelOneNewformBasis]
  rw [← f.eq_div_of_heckeTCuspLevelOne_eq_smul h1 hT]
  exact hT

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

/-- Nonzero scalar multiples give the same unitary coefficients. -/
@[simp]
theorem unitaryHeckeCoeff_smul {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    (c • f).unitaryHeckeCoeff n = f.unitaryHeckeCoeff n := by
  simp only [unitaryHeckeCoeff_def, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul,
    smul_eq_mul, mul_div_mul_left _ _ hc]

include h in
/-- The unitary coefficients are real even when the original form has been scaled by
a nonreal scalar. -/
@[simp]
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
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul,
    smul_eq_mul] at hmn
  -- Divide the classical coefficient identity by a(1) and the weight factor at mn.
  rw [unitaryHeckeCoeff_def, unitaryHeckeCoeff_def, div_mul_div_comm,
    mul_comm (_ / _) (_ / _), ← mul_div_assoc, hmn, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hdm, hdn⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)
  have hd₂ : d ^ 2 ∣ m * n := by simpa only [sq] using Nat.mul_dvd_mul hdm hdn
  -- The factor from d² in the denominator cancels the classical weight d^(k-1).
  rw [unitaryHeckeCoeff_def, Nat.cast_div_charZero hd₂, Nat.cast_mul, Nat.cast_pow,
    Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.sq_rpow_div_two (Nat.cast_nonneg d), Real.rpow_intCast]
  push_cast
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm ((d : ℂ) ^ (k - 1))]

include h in
/-- The unitary coefficients form a normalized Hecke eigensequence with second
Euler coefficient one at every prime. -/
theorem isHeckeEigensequence_unitaryHeckeCoeff (hf : f ≠ 0) :
    IsHeckeEigensequence 1 f.unitaryHeckeCoeff := by
  refine ⟨f.unitaryHeckeCoeff_one
    (f.qExpansion_coeff_one_ne_zero_of_forall_prime_heckeTCuspLevelOne h hf), ?_⟩
  intro p hp m
  rw [mul_comm (f.unitaryHeckeCoeff p), f.unitaryHeckeCoeff_mul_eq_sum_divisors_gcd h,
    mul_comm p m, ← Nat.divisors_filter_dvd_of_dvd hp.ne_zero (Nat.gcd_dvd_right m p),
    Finset.sum_filter, hp.sum_divisors]
  simp [Nat.dvd_gcd_iff, sq, Nat.mul_div_mul_right _ _ hp.pos, add_comm]

include h in
/-- At a prime square the unitary coefficient is the square of the prime coefficient
minus one, the trace polynomial for the adjoint Euler factor. -/
theorem unitaryHeckeCoeff_prime_sq (hf : f ≠ 0) {p : ℕ} (hp : p.Prime) :
    f.unitaryHeckeCoeff (p ^ 2) = f.unitaryHeckeCoeff p ^ 2 - 1 := by
  have ha := f.isHeckeEigensequence_unitaryHeckeCoeff h hf
  simpa [sq, ha.apply_one] using ha.apply_prime_pow_add_two hp 0

end CuspForm
