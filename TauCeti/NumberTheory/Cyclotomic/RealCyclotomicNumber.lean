/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.ExtendedCyclotomicNumber

import Mathlib.FieldTheory.Relrank
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.RingTheory.Norm.Basic
import TauCeti.RingTheory.Norm.Equiv

/-!
# The real cyclotomic numbers

Fix a compatible cyclotomic tower `(ζ_m)_m` in a field `Ω`, a subfield `K` of `Ω` and a positive
integer `p` (a prime in the applications). For `m ≥ 1` the **real `p`-extended cyclotomic number**
is the relative norm
`c_m^+ = N_{K(ζ_m)/K(ζ_m + ζ_m⁻¹)}(c_m) ∈ K(ζ_m + ζ_m⁻¹)`,
where `c_m = N_{K(ζ_{mp})/K(ζ_m)}(1 - ζ_{mp})` is the `p`-extended cyclotomic number. Over
`K = ℚ`, `ℚ(ζ_m)^+ = ℚ(ζ_m + ζ_m⁻¹)` is the maximal real subfield (the ray class field modulo `m`).
In the `1 - ζ` convention used here, Rubin's `c_m` (written with a tilde) and `c_{m∞}` (defined
with `ζ - 1`) are `(-1) ^ [ℚ(ζ_{mp}) : ℚ(ζ_m)^+] * c_m^+` and
`(-1) ^ [ℚ(ζ_{mp}) : ℚ(ζ_m)] * c_m` respectively (for instance at `p = 2` and `m = 1`,
`c_1 = c_1^+ = 2` whereas Rubin's values are `-2`).

Since `K(ζ_m + ζ_m⁻¹) = K(ζ_m)` when `m ≤ 2`, the relative norm has degree `1` there, so
`c_m^+ = c_m` unconditionally. Whenever `K(ζ_m + ζ_m⁻¹) = K` and `Φ_{mp}` is irreducible over
`K` (for instance `K = ℚ` and `m ≤ 3`), `c_m^+ = Φ_{mp}(1)`; in particular `c_1^+ = p` (for prime
`p` with `Φ_p` irreducible over `K`), `c_2^+ = 1` (when `p` has an odd prime divisor and `Φ_{2p}`
is irreducible over `K`), and `c_3^+ = Φ_{3p}(1)` (with `c_3^+ = 3` at `p = 3`, when `Φ_{3p}` is
irreducible over `K`).

When the relevant cyclotomic polynomials are irreducible over `K` (for instance `K = ℚ`), the real
family `(c_m^+)_m` inherits all of the Euler-system norm relations of `(c_m)_m` because the relative
norm `N_{K(ζ_m)/K(ζ_m + ζ_m⁻¹)}` commutes with the norms between levels and with the Galois action:

* `N_{K(ζ_{mp})^+/K(ζ_m)^+}(c_{mp}^+) = c_m^+` for every `m ≥ 1` (when `Φ_{mp^2}` is irreducible
  over `K`);
* `N_{K(ζ_{mℓ})^+/K(ζ_m)^+}(c_{mℓ}^+) = c_m^+` when `ℓ ∣ mp` (and `Φ_{mℓp}` is irreducible over
  `K`);
* `N_{K(ζ_{mℓ})^+/K(ζ_m)^+}(c_{mℓ}^+) * σ_ℓ⁻¹(c_m^+) = c_m^+` for a prime `ℓ` coprime to `mp` (when
  `Φ_{mℓp}` is irreducible over `K`, which also implies `Φ_m` is irreducible over `K`), where
  `σ_ℓ⁻¹` is the restriction to `K(ζ_m)^+` of the inverse of the exponent-`ℓ` automorphism
  `ζ_m ↦ ζ_m ^ ℓ` on `K(ζ_m)` (the inverse arithmetic Frobenius over `ℚ`, or at a prime of `K` with
  residue cardinality `ℓ`).

## Main definitions

* `TauCeti.CompatibleCyclotomicTower.realExtendedCyclotomicNumber`: the number
  `c_m^+ ∈ K(ζ_m + ζ_m⁻¹)`.

## Main results

* `TauCeti.CompatibleCyclotomicTower.realExtendedCyclotomicNumber_ne_zero`: `c_m^+ ≠ 0` unless
  `m = p = 1`.
* `TauCeti.CompatibleCyclotomicTower.coe_realExtendedCyclotomicNumber_of_le_two`: `c_m^+ = c_m`
  for `m ≤ 2`.
* `TauCeti.CompatibleCyclotomicTower.realExtendedCyclotomicNumber_eq_of_realField_eq_bot`:
  `c_m^+ = Φ_{mp}(1)` when `K(ζ_m + ζ_m⁻¹) = K` and `Φ_{mp}` is irreducible over `K`.
* `TauCeti.CompatibleCyclotomicTower.realExtendedCyclotomicNumber_one`,
  `TauCeti.CompatibleCyclotomicTower.realExtendedCyclotomicNumber_two`,
  `TauCeti.CompatibleCyclotomicTower.realExtendedCyclotomicNumber_three`: `c_1^+ = p` (for prime
  `p` with `Φ_p` irreducible over `K`), `c_2^+ = 1` (when `p` has an odd prime divisor and `Φ_{2p}`
  is irreducible over `K`), and `c_3^+ = Φ_{3p}(1)` (when `Φ_{3p}` is irreducible over `K`).
* `TauCeti.CompatibleCyclotomicTower.norm_realExtendedCyclotomicNumber_mul` and
  `TauCeti.CompatibleCyclotomicTower.norm_realExtendedCyclotomicNumber_mul_of_dvd`: the tower and
  dividing-prime norm relations for `c^+` (when `Φ_{mp^2}`, respectively `Φ_{mℓp}`, is irreducible
  over `K`).
* `norm_realExtendedCyclotomicNumber_mul_restrictNormal_autEquivPow_symm_inv_apply` and
  `norm_realExtendedCyclotomicNumber_mul_eq_div_restrictNormal_autEquivPow_symm_inv_apply` (in
  `TauCeti.CompatibleCyclotomicTower`): the auxiliary-prime norm relations for `c^+` when `ℓ ∤ mp`
  (when `Φ_{mℓp}` is irreducible over `K`, with the restricted inverse exponent-`ℓ` automorphism
  `ζ_m ↦ ζ_m ^ ℓ⁻¹`).

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Chapter III, §2.1 and Remark 2.1.
-/

public section

noncomputable section

open IntermediateField Polynomial

namespace TauCeti.CompatibleCyclotomicTower

section Basic

variable {Ω : Type*} [Field Ω] (T : CompatibleCyclotomicTower Ω)
variable (K : Type*) [Field K] [Algebra K Ω] (p : ℕ) [NeZero p]

/-- The **real `p`-extended cyclotomic number** `c_m^+ = N_{K(ζ_m)/K(ζ_m)^+}(c_m)` of a
compatible cyclotomic tower, an element of `K(ζ_m + ζ_m⁻¹)`. -/
def realExtendedCyclotomicNumber (m : ℕ) [NeZero m] : T.realField K m :=
  Algebra.norm (T.realField K m) (T.extendedCyclotomicNumber K p m)

variable (m : ℕ) [NeZero m]

theorem realExtendedCyclotomicNumber_def :
    T.realExtendedCyclotomicNumber K p m =
      Algebra.norm (T.realField K m) (T.extendedCyclotomicNumber K p m) :=
  (rfl)

/-- `c_m^+` is nonzero unless `m = p = 1`. -/
theorem realExtendedCyclotomicNumber_ne_zero (h : m * p ≠ 1) :
    T.realExtendedCyclotomicNumber K p m ≠ 0 := by
  rw [realExtendedCyclotomicNumber_def, ne_eq, Algebra.norm_eq_zero_iff]
  exact T.extendedCyclotomicNumber_ne_zero K p m h

variable {p m}

/-- For `m ≤ 2`, `K(ζ_m)^+ = K(ζ_m)` has index `1`, so `c_m^+ = c_m` inside `K(ζ_m)`. -/
theorem algebraMap_realExtendedCyclotomicNumber_of_le_two (hm : m ≤ 2) :
    algebraMap (T.realField K m) (T.field K m) (T.realExtendedCyclotomicNumber K p m) =
      T.extendedCyclotomicNumber K p m := by
  have h1 : relfinrank (T.realField K m) (T.field K m) = 1 :=
    relfinrank_eq_one_of_le (T.realField_eq_field_of_le_two K hm).ge
  have hfin : Module.finrank (T.realField K m) (T.field K m) = 1 := by
    rwa [relfinrank_eq_finrank_of_le (T.realField_le_field K m)] at h1
  rw [realExtendedCyclotomicNumber_def]
  exact Algebra.algebraMap_norm_of_finrank_eq_one hfin (T.extendedCyclotomicNumber K p m)

/-- For `m ≤ 2`, `c_m^+ = c_m` in `Ω`. -/
theorem coe_realExtendedCyclotomicNumber_of_le_two (hm : m ≤ 2) :
    (T.realExtendedCyclotomicNumber K p m : Ω) = (T.extendedCyclotomicNumber K p m : Ω) := by
  rw [← T.algebraMap_realField_field_apply K m]
  exact congrArg Subtype.val (T.algebraMap_realExtendedCyclotomicNumber_of_le_two K (p := p) hm)

/-- **Value when `K(ζ_m + ζ_m⁻¹) = K`**: `c_m^+ = Φ_{mp}(1)`, when `Φ_{mp}` is irreducible over
`K`. -/
theorem realExtendedCyclotomicNumber_eq_of_realField_eq_bot (hbot : T.realField K m = ⊥)
    (hirr : Irreducible (cyclotomic (m * p) K)) :
    T.realExtendedCyclotomicNumber K p m =
      algebraMap K (T.realField K m) ((cyclotomic (m * p) K).eval 1) := by
  have hfin : Module.finrank K (T.realField K m) = 1 := finrank_eq_one_iff.2 hbot
  have h : algebraMap K (T.realField K m) (Algebra.norm K (T.realExtendedCyclotomicNumber K p m)) =
      T.realExtendedCyclotomicNumber K p m :=
    Algebra.algebraMap_norm_of_finrank_eq_one hfin _
  rw [← h, realExtendedCyclotomicNumber_def, Algebra.norm_norm,
    T.norm_extendedCyclotomicNumber K m hirr]

/-- **The conductor-one value** `c_1^+ = p`, for a prime `p` with `Φ_p` irreducible over `K`. -/
theorem realExtendedCyclotomicNumber_one [Fact p.Prime] (hirr : Irreducible (cyclotomic p K)) :
    T.realExtendedCyclotomicNumber K p 1 = p :=
  (algebraMap (T.realField K 1) (T.field K 1)).injective <| by
    rw [T.algebraMap_realExtendedCyclotomicNumber_of_le_two K (by omega),
      T.extendedCyclotomicNumber_one K hirr, map_natCast]

/-- **The conductor-two value** `c_2^+ = 1`, when `p` has an odd prime divisor and `Φ_{2p}` is
irreducible over `K`. -/
theorem realExtendedCyclotomicNumber_two (hp : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ p)
    (hirr : Irreducible (cyclotomic (2 * p) K)) :
    T.realExtendedCyclotomicNumber K p 2 = 1 :=
  (algebraMap (T.realField K 2) (T.field K 2)).injective <| by
    rw [T.algebraMap_realExtendedCyclotomicNumber_of_le_two K (by omega),
      T.extendedCyclotomicNumber_two K hp hirr, map_one]

/-- **The conductor-three value** `c_3^+ = Φ_{3p}(1)` when `Φ_{3p}` is irreducible over `K`,
since `K(ζ_3)^+ = K` and `N_{K(ζ_3)/K}(c_3) = Φ_{3p}(1)`. -/
theorem realExtendedCyclotomicNumber_three (hirr : Irreducible (cyclotomic (3 * p) K)) :
    T.realExtendedCyclotomicNumber K p 3 =
      algebraMap K (T.realField K 3) ((cyclotomic (3 * p) K).eval 1) :=
  T.realExtendedCyclotomicNumber_eq_of_realField_eq_bot K (T.realField_three K) hirr

end Basic

section NormRelations

variable {Ω : Type*} [Field Ω] (T : CompatibleCyclotomicTower Ω)
variable (K : Type*) [Field K] [Algebra K Ω] {p : ℕ} [NeZero p] (m : ℕ) [NeZero m]

private theorem norm_realField_mul_eq_norm_field {ℓ : ℕ} [NeZero ℓ] :
    letI := T.realFieldAlgebra K (dvd_mul_right m ℓ)
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.realField K m) (T.realExtendedCyclotomicNumber K p (m * ℓ)) =
      Algebra.norm (T.realField K m)
        (Algebra.norm (T.field K m) (T.extendedCyclotomicNumber K p (m * ℓ))) := by
  let _ : Algebra (T.realField K m) (T.realField K (m * ℓ)) :=
    T.realFieldAlgebra K (dvd_mul_right m ℓ)
  let _ : Algebra (T.realField K m) (T.field K (m * ℓ)) :=
    (inclusion ((T.realField_le K (dvd_mul_right m ℓ)).trans
      (T.realField_le_field K (m * ℓ)))).toAlgebra
  let _ : Algebra (T.field K m) (T.field K (m * ℓ)) := T.fieldAlgebra K (dvd_mul_right m ℓ)
  have _ : IsScalarTower (T.realField K m) (T.realField K (m * ℓ)) (T.field K (m * ℓ)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower (T.realField K m) (T.field K m) (T.field K (m * ℓ)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  rw [realExtendedCyclotomicNumber_def, Algebra.norm_norm, Algebra.norm_norm]

/-- **Auxiliary-prime norm relation for `c^+` when `ℓ ∣ mp`**:
`N_{K(ζ_{mℓ})^+/K(ζ_m)^+}(c_{mℓ}^+) = c_m^+`, provided `Φ_{mℓp}` is irreducible over `K`. -/
theorem norm_realExtendedCyclotomicNumber_mul_of_dvd {ℓ : ℕ} [NeZero ℓ]
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : ℓ ∣ m * p) :
    letI := T.realFieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.realField K m) (T.realExtendedCyclotomicNumber K p (m * ℓ)) =
      T.realExtendedCyclotomicNumber K p m := by
  let _ := T.realFieldAlgebra K (dvd_mul_right m ℓ)
  let _ := T.fieldAlgebra K (dvd_mul_right m ℓ)
  rw [T.norm_realField_mul_eq_norm_field K m,
    T.norm_extendedCyclotomicNumber_mul_of_dvd K m hirr h, realExtendedCyclotomicNumber_def]

/-- **Tower norm relation for `c^+`**: `N_{K(ζ_{mp})^+/K(ζ_m)^+}(c_{mp}^+) = c_m^+` for every
`m ≥ 1`, provided `Φ_{mp^2}` is irreducible over `K`. -/
theorem norm_realExtendedCyclotomicNumber_mul (hirr : Irreducible (cyclotomic (m * p * p) K)) :
    letI := T.realFieldAlgebra K (dvd_mul_right m p)
    Algebra.norm (T.realField K m) (T.realExtendedCyclotomicNumber K p (m * p)) =
      T.realExtendedCyclotomicNumber K p m :=
  T.norm_realExtendedCyclotomicNumber_mul_of_dvd K m hirr (dvd_mul_left p m)

/-- **Auxiliary-prime norm relation for `c^+` when `ℓ` is prime to `mp`**:
`N_{K(ζ_{mℓ})^+/K(ζ_m)^+}(c_{mℓ}^+) * σ_ℓ⁻¹(c_m^+) = c_m^+` provided `Φ_{mℓp}` is irreducible
over `K` (which also implies `Φ_m` is irreducible over `K`), where `σ_ℓ⁻¹` is the restriction to
`K(ζ_m)^+` of the inverse of the exponent-`ℓ` automorphism `ζ_m ↦ ζ_m ^ ℓ` on `K(ζ_m)` (the
inverse arithmetic Frobenius over `ℚ`, or at a prime of `K` with residue cardinality `ℓ`). Holds
at `m = 1` as well. -/
theorem norm_realExtendedCyclotomicNumber_mul_restrictNormal_autEquivPow_symm_inv_apply
    {ℓ : ℕ} [Fact ℓ.Prime] (hirr : Irreducible (cyclotomic (m * ℓ * p) K))
    (hcop : ℓ.Coprime (m * p)) :
    letI := T.realFieldAlgebra K (dvd_mul_right m ℓ)
    haveI := IsCyclotomicExtension.neZero' (m * ℓ * p) K (T.field K (m * ℓ * p))
    Algebra.norm (T.realField K m) (T.realExtendedCyclotomicNumber K p (m * ℓ)) *
        (((IsCyclotomicExtension.autEquivPow (T.field K m)
          (TauCeti.irreducible_cyclotomic_of_dvd hirr
            (dvd_mul_of_dvd_left (dvd_mul_right m ℓ) p))).symm
          (ZMod.unitOfCoprime ℓ (hcop.coprime_dvd_right (dvd_mul_right m p)))⁻¹).restrictNormal
          (T.realField K m)) (T.realExtendedCyclotomicNumber K p m) =
      T.realExtendedCyclotomicNumber K p m := by
  let _ := T.realFieldAlgebra K (dvd_mul_right m ℓ)
  let _ := T.fieldAlgebra K (dvd_mul_right m ℓ)
  have := IsCyclotomicExtension.neZero' (m * ℓ * p) K (T.field K (m * ℓ * p))
  set hirr_m := TauCeti.irreducible_cyclotomic_of_dvd hirr
    (dvd_mul_of_dvd_left (dvd_mul_right m ℓ) p)
  set σ := (IsCyclotomicExtension.autEquivPow (T.field K m) hirr_m).symm
    (ZMod.unitOfCoprime ℓ (hcop.coprime_dvd_right (dvd_mul_right m p)))⁻¹
  rw [T.norm_realField_mul_eq_norm_field K m, realExtendedCyclotomicNumber_def,
    σ.restrictNormal_norm (F := T.realField K m), ← map_mul,
    T.norm_extendedCyclotomicNumber_mul_autEquivPow_symm_inv_apply K m hirr hcop]

/-- **Auxiliary-prime norm relation for `c^+` as a quotient**: for `mp > 1` and a prime `ℓ`
coprime to `mp`, `N_{K(ζ_{mℓ})^+/K(ζ_m)^+}(c_{mℓ}^+) = c_m^+ / σ_ℓ⁻¹(c_m^+)` provided `Φ_{mℓp}`
is irreducible over `K` (which also implies `Φ_m` is irreducible over `K`), where `σ_ℓ⁻¹` is the
restriction to `K(ζ_m)^+` of the inverse of the exponent-`ℓ` automorphism `ζ_m ↦ ζ_m ^ ℓ` on
`K(ζ_m)` (the inverse arithmetic Frobenius over `ℚ`, or at a prime of `K` with residue cardinality
`ℓ`). -/
theorem norm_realExtendedCyclotomicNumber_mul_eq_div_restrictNormal_autEquivPow_symm_inv_apply
    {ℓ : ℕ} [Fact ℓ.Prime] (hirr : Irreducible (cyclotomic (m * ℓ * p) K))
    (hcop : ℓ.Coprime (m * p)) (hmp : 1 < m * p) :
    letI := T.realFieldAlgebra K (dvd_mul_right m ℓ)
    haveI := IsCyclotomicExtension.neZero' (m * ℓ * p) K (T.field K (m * ℓ * p))
    Algebra.norm (T.realField K m) (T.realExtendedCyclotomicNumber K p (m * ℓ)) =
      T.realExtendedCyclotomicNumber K p m /
        (((IsCyclotomicExtension.autEquivPow (T.field K m)
          (TauCeti.irreducible_cyclotomic_of_dvd hirr
            (dvd_mul_of_dvd_left (dvd_mul_right m ℓ) p))).symm
          (ZMod.unitOfCoprime ℓ (hcop.coprime_dvd_right (dvd_mul_right m p)))⁻¹).restrictNormal
          (T.realField K m)) (T.realExtendedCyclotomicNumber K p m) := by
  refine eq_div_of_mul_eq ?_
    (T.norm_realExtendedCyclotomicNumber_mul_restrictNormal_autEquivPow_symm_inv_apply
      K m hirr hcop)
  exact (_root_.map_ne_zero _).2 (T.realExtendedCyclotomicNumber_ne_zero K p m hmp.ne')

end NormRelations

end TauCeti.CompatibleCyclotomicTower

/-! ### Checks for `c_m^+`

* For `p = 3`, `ℚ(μ_3)^+ = ℚ` and `c_3^+ = 3`.
* For every prime `p`, `c_1^+ = p`.
-/

section Examples

example {Ω : Type*} [Field Ω] [CharZero Ω] (T : TauCeti.CompatibleCyclotomicTower Ω) :
    T.realExtendedCyclotomicNumber ℚ 3 3 = 3 := by
  rw [T.realExtendedCyclotomicNumber_three ℚ (cyclotomic.irreducible_rat (by norm_num))]
  -- `eval_one_cyclotomic_prime_pow` expects `p ^ (k + 1)`.
  rw [show (3 * 3 : ℕ) = 3 ^ (1 + 1) by norm_num]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Polynomial.eval_one_cyclotomic_prime_pow]
  norm_num

example {Ω : Type*} [Field Ω] [CharZero Ω] (T : TauCeti.CompatibleCyclotomicTower Ω)
    (p : ℕ) [Fact p.Prime] :
    T.realExtendedCyclotomicNumber ℚ p 1 = p :=
  T.realExtendedCyclotomicNumber_one ℚ (cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)

end Examples
