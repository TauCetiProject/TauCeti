/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The full creation exponential on Heisenberg Fock space

The positive-power factor of the charged field is the genuine formal exponential
of the series whose coefficient at `j > 0` is `ι (single (j-1) h) / j`.
Its definition uses `PowerSeries.exp` and admissible power-series substitution,
without a rank bound or a truncation of the exponential.
For the rank-one complex lattice construction, see Frenkel, *Vertex Algebras and
Algebraic Curves*, arXiv:math/0007054v4, §3.3, printed page 875-13, in the displayed
formula for the charged field. Its negative modes give this factor after reindexing
by `j = -n`.
-/

public section

namespace TauCeti.HeisenbergFockSpace

open _root_.SymmetricAlgebra PowerSeries

variable {R H : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]

/-- The exponent of the creation factor, with zero constant term. -/
noncomputable def creationExponent (h : H) : PowerSeries (HeisenbergFockSpace R H) :=
  PowerSeries.mk fun j ↦ if j = 0 then 0 else
    algebraMap ℚ R (1 / (j : ℚ)) • ι R (ℕ →₀ H) (Finsupp.single (j - 1) h)

/-- The constant coefficient is zero. For `j > 0`, the coefficient at `j` is `1/j` times
the creation generator `ι (single (j - 1) h)`. -/
@[simp]
theorem coeff_creationExponent (h : H) (j : ℕ) :
    PowerSeries.coeff j (creationExponent (R := R) h) =
      if j = 0 then 0 else
        algebraMap ℚ R (1 / (j : ℚ)) • ι R (ℕ →₀ H) (Finsupp.single (j - 1) h) := by
  rw [creationExponent, PowerSeries.coeff_mk]

/-- The exponent has zero constant term, so formal substitution is admissible. -/
@[simp]
theorem constantCoeff_creationExponent (h : H) :
    PowerSeries.constantCoeff (creationExponent (R := R) h) = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

/-- The entire exponent can be substituted into any power series. -/
theorem hasSubst_creationExponent (h : H) :
    PowerSeries.HasSubst (creationExponent (R := R) h) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_creationExponent h)

/-- The full creation exponential `E⁻(h,z)`, defined by genuine power-series substitution. -/
noncomputable def creationExponential (h : H) : PowerSeries (HeisenbergFockSpace R H) :=
  (PowerSeries.exp R).subst (creationExponent h)

/-- The creation exponential is the formal exponential substituted at its exponent. -/
theorem creationExponential_def (h : H) :
    creationExponential (R := R) h = (PowerSeries.exp R).subst (creationExponent h) :=
  (rfl)

/-- Every coefficient of the full exponential is the finite formal substitution sum. -/
theorem coeff_creationExponential (h : H) (j : ℕ) :
    PowerSeries.coeff j (creationExponential (R := R) h) =
      finsum fun d : ℕ ↦ algebraMap ℚ R (1 / (d.factorial : ℚ)) •
        PowerSeries.coeff j (creationExponent (R := R) h ^ d) := by
  rw [creationExponential, PowerSeries.coeff_subst' (hasSubst_creationExponent h)]
  simp only [PowerSeries.coeff_exp]

/-- The creation exponential has vacuum coefficient one. -/
@[simp]
theorem constantCoeff_creationExponential (h : H) :
    PowerSeries.constantCoeff (creationExponential (R := R) h) = 1 := by
  unfold creationExponential
  simpa only [← PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_exp, map_one] using
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (constantCoeff_creationExponent (R := R) h) (PowerSeries.exp R)

/-- The coefficient of degree one is the first creation generator. -/
@[simp]
theorem coeff_one_creationExponential (h : H) :
    PowerSeries.coeff 1 (creationExponential (R := R) h) =
      ι R (ℕ →₀ H) (Finsupp.single 0 h) := by
  rw [coeff_creationExponential, finsum_eq_single _ 1]
  · simp
  · intro d hd
    rw [PowerSeries.coeff_one_pow, constantCoeff_creationExponent]
    have hz : d = 0 ∨ d - 1 ≠ 0 := by omega
    rcases hz with rfl | hz
    · simp
    · simp [zero_pow hz]

/-- The second coefficient includes both the square and the next creation generator. -/
@[simp]
theorem coeff_two_creationExponential (h : H) :
    PowerSeries.coeff 2 (creationExponential (R := R) h) =
      algebraMap ℚ R (1 / 2) •
        (ι R (ℕ →₀ H) (Finsupp.single 0 h)) ^ 2 +
      algebraMap ℚ R (1 / 2) • ι R (ℕ →₀ H) (Finsupp.single 1 h) := by
  rw [creationExponential_def,
    PowerSeries.coeff_subst_eq_sum_range _ (constantCoeff_creationExponent h)]
  simp only [PowerSeries.coeff_exp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  -- The degree-two antidiagonal computes to the three pairs with sum two.
  have ha : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  simp [pow_two, PowerSeries.coeff_mul, ha, add_comm]

/-- The exponent respects addition of arbitrary Heisenberg vectors. -/
@[simp]
theorem creationExponent_add (h k : H) :
    creationExponent (R := R) (h + k) = creationExponent h + creationExponent k := by
  ext j
  simp only [coeff_creationExponent, map_add]
  split_ifs <;> simp [Finsupp.single_add, smul_add]

end TauCeti.HeisenbergFockSpace
