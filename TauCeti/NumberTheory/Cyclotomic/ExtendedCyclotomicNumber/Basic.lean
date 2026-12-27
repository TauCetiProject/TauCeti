/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.NumberTheory.Cyclotomic.CompatibleTower
public import TauCeti.NumberTheory.NumberField.Cyclotomic.CircularUnits.Basic

import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.DistributionRelation
import TauCeti.NumberTheory.Cyclotomic.NormRelation
import TauCeti.RingTheory.IntegralClosure.IsIntegralClosure.Units
import TauCeti.RingTheory.Norm.Basic
import TauCeti.RingTheory.Norm.Equiv
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# The `p`-extended cyclotomic numbers

Fix a compatible cyclotomic tower `(ζ_m)_m` in a field `Ω`, a subfield `K` of `Ω` and a positive
integer `p` (a prime in the applications). For `m ≥ 1` the **`p`-extended cyclotomic number** is
the relative norm
`c_m = N_{K(ζ_{mp})/K(ζ_m)}(1 - ζ_{mp}) ∈ K(ζ_m)`, which Rubin writes with a tilde.
Over `K = ℚ` these are the numbers from which Rubin builds the Euler system of cyclotomic units:
the extra norm from level `mp` makes the family norm-compatible in the `p`-direction. In Rubin's
`ζ - 1` normalization the same norm is `(-1) ^ [K(ζ_{mp}) : K(ζ_m)] * c_m`.

When `Φ_{mp}` is irreducible over `K` (for instance `K = ℚ`), the distribution relation for `1 - ζ`
computes `c_m` at each level:

* if `p ∣ m`, then `c_m = 1 - ζ_m`;
* if `p` is a prime not dividing `m` and `p * p' ≡ 1 [MOD m]`, then
  `c_m * (1 - ζ_m ^ p') = 1 - ζ_m`, so for `m > 1` the number `c_m` is `(1 - ζ_m) ^ (1 - σ_p⁻¹)`;
  this is how the extra norm loses information when `p ∤ m`, and it can make an individual `c_m` a
  root of unity;
* `c_1 = p` for `p` prime.

The numbers `c_m` satisfy the norm relations of an Euler system, again when the relevant cyclotomic
polynomial is irreducible over `K`:

* if `ℓ ∣ mp`, then `N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) = c_m`; for `ℓ = p` this is the tower relation
  `N_{K(ζ_{mp})/K(ζ_m)}(c_{mp}) = c_m`;
* if `ℓ` is a prime not dividing `mp`, then `N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) * σ_ℓ⁻¹(c_m) = c_m`, where
  `σ_ℓ ∈ Gal(K(ζ_m)/K)` is the arithmetic Frobenius `ζ_m ↦ ζ_m ^ ℓ`. Multiplicatively the norm
  is `c_m ^ (1 - σ_ℓ⁻¹)`, with Euler polynomial `1 - X`, and there is no exception at `m = 1`.

Under the same irreducibility, the norm of `c_m` down to `K` is `Φ_{mp}(1)`. In particular
`N_{K(ζ_{p^k})/K}(c_{p^k}) = p` for every `k`, so when `K` has characteristic zero none of the
numbers `c_{p^k}` is a root of unity: unlike the torsion numbers `(ζ⁻¹ - 1) / (ζ - 1) = -ζ⁻¹`, the
family `c` is not torsion.

The **real** `p`-extended cyclotomic number is `c_m^+ = N_{K(ζ_m)/K(ζ_m + ζ_m⁻¹)}(c_m)`, the norm of
`c_m` to the real field of the tower; over `ℚ` this is Rubin's number attached to the ray class
field `ℚ(μ_m)^+` modulo `m`, while `c_m` is attached to `ℚ(μ_m)`, the ray class field modulo `m∞`.
For `m > 2` it is `c_m * σ(c_m)` for any automorphism `σ` inverting `ζ_m`, so in `ℂ` over `ℚ` it
is the positive real number `c_m * conj(c_m)`; for `m ≤ 2` it is `c_m` itself, so `c_1^+ = p`.
Since the norms to the real fields commute with the norms between levels and with the Galois
action, the family `c^+` satisfies the same Euler-system relations as `c`:
`N(c_{mℓ}^+) = c_m^+` if `ℓ ∣ mp`, and `N(c_{mℓ}^+) * σ_ℓ⁻¹(c_m^+) = c_m^+` for a prime `ℓ ∤ mp`,
with `σ_ℓ` restricted to the real field.

For an automorphism `σ` of `K(ζ_m) / K`, the **smoothed** number `σ(c_m) / c_m`, written
multiplicatively `c_m ^ (σ - 1)`, is the value of a unit of the ring of integers of `K(ζ_m)` (the
integral closure of `ℤ`) unless `m = p = 1`, even when `c_m` itself is not a unit; this needs no
irreducibility of a cyclotomic polynomial. If `σ` raises `ζ_m` to the power `a`, `p ∣ m` and
`Φ_{mp}` is irreducible over `K`, it is the cyclotomic ratio `(ζ_m ^ a - 1) / (ζ_m - 1)`. Since
the norms between levels commute with restriction of automorphisms, the smoothed numbers attached
to an automorphism `τ` of `K(ζ_{mℓ}) / K` and to its restriction `σ` to `K(ζ_m)` satisfy the norm
relations of `c` when `Φ_{mℓp}` is irreducible over `K`, with the same Euler factor `1 - σ_ℓ⁻¹`
at a prime `ℓ ∤ mp`. This applies to the automorphisms raising `ζ_{mℓ}` and `ζ_m` to the same
power `a`.

## Main definitions

* `TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber`: the number `c_m ∈ K(ζ_m)`.
* `TauCeti.CompatibleCyclotomicTower.realExtendedCyclotomicNumber`: the real number
  `c_m^+ ∈ K(ζ_m + ζ_m⁻¹)`.

## Main results

* `TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber_of_dvd`: `c_m = 1 - ζ_m` if
  `p ∣ m`.
* `TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber_mul_one_sub_pow_of_not_dvd`:
  `c_m * (1 - ζ_m ^ p') = 1 - ζ_m` if `p` is a prime not dividing `m`.
* `TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber_one`: `c_1 = p`.
* `TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber_ne_zero`: `c_m ≠ 0` unless
  `m = p = 1`.
* `TauCeti.CompatibleCyclotomicTower.norm_zeta_mul_sub_one`: Rubin's normalization
  `N(ζ_{mp} - 1) = (-1) ^ [K(ζ_{mp}) : K(ζ_m)] * c_m`.
* `TauCeti.CompatibleCyclotomicTower.norm_extendedCyclotomicNumber_mul_of_dvd`:
  `N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) = c_m` if `ℓ ∣ mp`.
* `TauCeti.CompatibleCyclotomicTower.norm_extendedCyclotomicNumber_mul_self`: the tower relation
  `N_{K(ζ_{mp})/K(ζ_m)}(c_{mp}) = c_m`.
* `norm_extendedCyclotomicNumber_mul_mul_autEquivPow_symm_inv_apply` and its quotient form
  `norm_extendedCyclotomicNumber_mul_eq_div_autEquivPow_symm_inv_apply` (in the namespace
  `TauCeti.CompatibleCyclotomicTower`): the auxiliary-prime relation
  `N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) = c_m ^ (1 - σ_ℓ⁻¹)` for a prime `ℓ ∤ mp`.
* `TauCeti.CompatibleCyclotomicTower.norm_extendedCyclotomicNumber`:
  `N_{K(ζ_m)/K}(c_m) = Φ_{mp}(1)`.
* `TauCeti.CompatibleCyclotomicTower.not_isOfFinOrder_extendedCyclotomicNumber_pow`: `c_{p^k}`
  is not a root of unity.
* `TauCeti.CompatibleCyclotomicTower.algebraMap_realExtendedCyclotomicNumber_of_two_lt` and
  `TauCeti.CompatibleCyclotomicTower.algebraMap_realExtendedCyclotomicNumber_of_le_two`:
  `c_m^+ = c_m * σ(c_m)` for `m > 2` and `c_m^+ = c_m` for `m ≤ 2`.
* `TauCeti.CompatibleCyclotomicTower.coe_realExtendedCyclotomicNumber_eq_mul_conj` and
  `TauCeti.CompatibleCyclotomicTower.coe_realExtendedCyclotomicNumber_pos`: in `ℂ`, for `m > 2`,
  `c_m^+ = c_m * conj(c_m) > 0`.
* `TauCeti.CompatibleCyclotomicTower.realExtendedCyclotomicNumber_ne_zero` and
  `TauCeti.CompatibleCyclotomicTower.realExtendedCyclotomicNumber_one`: `c_m^+ ≠ 0` unless
  `m = p = 1`, and `c_1^+ = p`.
* `TauCeti.CompatibleCyclotomicTower.norm_realExtendedCyclotomicNumber_mul_of_dvd`,
  `TauCeti.CompatibleCyclotomicTower.norm_realExtendedCyclotomicNumber_mul_self` and
  `norm_realExtendedCyclotomicNumber_mul_mul_restrictNormal_apply` with its quotient form
  `norm_realExtendedCyclotomicNumber_mul_eq_div_restrictNormal_apply` (in the namespace
  `TauCeti.CompatibleCyclotomicTower`): the norm relations of `c^+`.
* `apply_extendedCyclotomicNumber_div_eq_cyclotomicRatio_of_dvd` (in the namespace
  `TauCeti.CompatibleCyclotomicTower`): `σ(c_m) / c_m = (ζ_m ^ a - 1) / (ζ_m - 1)` if `p ∣ m`,
  `σ ζ_m = ζ_m ^ a` and `Φ_{mp}` is irreducible over `K`.
* `TauCeti.CompatibleCyclotomicTower.isIntegral_apply_extendedCyclotomicNumber_div` and
  `TauCeti.CompatibleCyclotomicTower.exists_unit_eq_apply_extendedCyclotomicNumber_div`: the
  smoothed numbers are integral over `ℤ`, and unless `m = p = 1` they are units of the ring of
  integers.
* `TauCeti.CompatibleCyclotomicTower.norm_apply_extendedCyclotomicNumber_div_of_dvd`,
  `norm_apply_extendedCyclotomicNumber_div_mul_autEquivPow_symm_inv_apply` and its quotient form
  `norm_apply_extendedCyclotomicNumber_div_eq_div_autEquivPow_symm_inv_apply` (in the namespace
  `TauCeti.CompatibleCyclotomicTower`): the norm relations of the smoothed numbers.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Chapter III, §2.1 and Remark 2.1.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  arXiv:2309.15692v2, §10.2 (the smoothed units `c_n(a)`, Lemma 10.3) and §10.5.
-/

public section

noncomputable section

open IntermediateField Polynomial

namespace TauCeti.CompatibleCyclotomicTower

variable {Ω : Type*} [Field Ω] (T : CompatibleCyclotomicTower Ω)
variable (K : Type*) [Field K] [Algebra K Ω] (p : ℕ) [NeZero p]

/-- The **`p`-extended cyclotomic number** `c_m = N_{K(ζ_{mp})/K(ζ_m)}(1 - ζ_{mp})` of a compatible
cyclotomic tower, an element of `K(ζ_m)`. Here `K(ζ_{mp})` is a `K(ζ_m)`-algebra through the
inclusion of fields of the tower. -/
def extendedCyclotomicNumber (m : ℕ) [NeZero m] : T.field K m :=
  letI := T.fieldAlgebra K (dvd_mul_right m p)
  Algebra.norm (T.field K m) (1 - T.zeta K (m * p))

variable (m : ℕ) [NeZero m]

theorem extendedCyclotomicNumber_def :
    letI := T.fieldAlgebra K (dvd_mul_right m p)
    T.extendedCyclotomicNumber K p m = Algebra.norm (T.field K m) (1 - T.zeta K (m * p)) :=
  (rfl)

/-- `c_m` is nonzero unless `m = p = 1`, in which case it is `1 - ζ_1 = 0`. -/
theorem extendedCyclotomicNumber_ne_zero (h : m * p ≠ 1) :
    T.extendedCyclotomicNumber K p m ≠ 0 := by
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  have := T.finite_fieldAlgebra K (dvd_mul_right m p)
  rw [extendedCyclotomicNumber_def, ne_eq, Algebra.norm_eq_zero_iff, sub_eq_zero]
  refine fun h1 ↦ (T.isPrimitiveRoot_zeta K (m * p)).ne_one ?_ h1.symm
  have := NeZero.ne (m * p)
  omega

/-- **Rubin's normalization.** The relative norm of `ζ_{mp} - 1` is `c_m` up to the sign
`(-1) ^ [K(ζ_{mp}) : K(ζ_m)]`. -/
theorem norm_zeta_mul_sub_one :
    letI := T.fieldAlgebra K (dvd_mul_right m p)
    Algebra.norm (T.field K m) (T.zeta K (m * p) - 1) =
      (-1) ^ Module.finrank (T.field K m) (T.field K (m * p)) *
        T.extendedCyclotomicNumber K p m := by
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  rw [← neg_sub, Algebra.norm_neg, extendedCyclotomicNumber_def]

variable {p}

/-- **`c_m` when `p ∣ m`**: if `p` divides `m`, then `c_m = 1 - ζ_m`, provided `Φ_{mp}` is
irreducible over `K`. -/
theorem extendedCyclotomicNumber_of_dvd (hirr : Irreducible (cyclotomic (m * p) K)) (h : p ∣ m) :
    T.extendedCyclotomicNumber K p m = 1 - T.zeta K m := by
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  have := T.isScalarTower_fieldAlgebra K (dvd_mul_right m p)
  exact (T.isPrimitiveRoot_zeta K (m * p)).norm_one_sub_of_dvd hirr
    (by rw [T.algebraMap_zeta K, Nat.mul_div_cancel_left p (NeZero.pos m)]) h

/-- **`c_m` when `p ∤ m`**: if the prime `p` does not divide `m` and `p * p' ≡ 1 [MOD m]`, then
`c_m * (1 - ζ_m ^ p') = 1 - ζ_m`, provided `Φ_{mp}` is irreducible over `K`. Here `ζ_m ^ p'` is
the image of `ζ_m` under the inverse of the arithmetic Frobenius at `p`, so for `m > 1` this says
`c_m = (1 - ζ_m) ^ (1 - σ_p⁻¹)`. -/
theorem extendedCyclotomicNumber_mul_one_sub_pow_of_not_dvd [Fact p.Prime]
    (hirr : Irreducible (cyclotomic (m * p) K)) (h : ¬p ∣ m) {p' : ℕ} (hp' : p * p' ≡ 1 [MOD m]) :
    T.extendedCyclotomicNumber K p m * (1 - T.zeta K m ^ p') = 1 - T.zeta K m := by
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  have := T.isScalarTower_fieldAlgebra K (dvd_mul_right m p)
  exact (T.isPrimitiveRoot_zeta K (m * p)).norm_one_sub_mul_one_sub_pow_of_not_dvd hirr
    (by rw [T.algebraMap_zeta K, Nat.mul_div_cancel_left p (NeZero.pos m)]) h hp'

/-! ### Norm relations

Along the square `K(ζ_m) ⊆ K(ζ_{mp})`, `K(ζ_{mℓ}) ⊆ K(ζ_{mℓp})`, the norm relations for `1 - ζ`
(`IsPrimitiveRoot.norm_norm_one_sub_of_dvd` and
`IsPrimitiveRoot.norm_norm_one_sub_mul_autEquivPow_symm_inv_apply`) become norm relations between
the numbers `c_{mℓ}` and `c_m`. These are the norm relations of the Euler system of cyclotomic
units, with Euler polynomial `1 - X` at every prime `ℓ ∤ mp`. -/

/-! The square has top field `K(ζ_{mℓp})`, which `IsPrimitiveRoot.norm_norm_one_sub_of_dvd` and
`IsPrimitiveRoot.norm_norm_one_sub_mul_autEquivPow_symm_inv_apply` see as the `mpℓ`-th
cyclotomic extension of `K` over `K(ζ_{mp})`. The following private facts do this reindexing. -/

section Reindex

variable (p)

/-- `K(ζ_{mℓp})` is the `mpℓ`-th cyclotomic extension of `K`. -/
private theorem isCyclotomicExtension_mul_mul_comm (ℓ : ℕ) [NeZero ℓ] :
    IsCyclotomicExtension {m * p * ℓ} K (T.field K (m * ℓ * p)) :=
  mul_right_comm m ℓ p ▸ inferInstance

/-- `ζ_{mℓp}` is a primitive `mpℓ`-th root of unity. -/
private theorem isPrimitiveRoot_zeta_mul_mul_comm (ℓ : ℕ) [NeZero ℓ] :
    IsPrimitiveRoot (T.zeta K (m * ℓ * p)) (m * p * ℓ) :=
  mul_right_comm m ℓ p ▸ T.isPrimitiveRoot_zeta K _

/-- The inclusion `K(ζ_{mp}) → K(ζ_{mℓp})` sends `ζ_{mp}` to `ζ_{mℓp} ^ ℓ`. -/
private theorem algebraMap_zeta_mul_mul_comm (ℓ : ℕ) [NeZero ℓ] :
    letI := T.fieldAlgebra K (mul_dvd_mul_right (dvd_mul_right m ℓ) p)
    algebraMap (T.field K (m * p)) (T.field K (m * ℓ * p)) (T.zeta K (m * p)) =
      T.zeta K (m * ℓ * p) ^ ℓ := by
  rw [T.algebraMap_zeta K]
  congr 1
  rw [mul_right_comm, Nat.mul_div_cancel_left ℓ (NeZero.pos (m * p))]

end Reindex

/-- **The norm relation when `ℓ ∣ mp`**: if `ℓ` divides `m * p`, then
`N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) = c_m`, provided `Φ_{mℓp}` is irreducible over `K`. This covers every
prime `ℓ ∣ m` and, for `ℓ = p`, the tower relation
`TauCeti.CompatibleCyclotomicTower.norm_extendedCyclotomicNumber_mul_self`. -/
theorem norm_extendedCyclotomicNumber_mul_of_dvd {ℓ : ℕ} [NeZero ℓ]
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : ℓ ∣ m * p) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.field K m) (T.extendedCyclotomicNumber K p (m * ℓ)) =
      T.extendedCyclotomicNumber K p m := by
  -- Apply the norm relation for `1 - ζ_{mℓp}` with `M = K(ζ_{mp})`, `N = K(ζ_{mℓp})` and the
  -- intermediate field `K(ζ_{mℓ})` of `N / K(ζ_m)`.
  have hmp : m * p ∣ m * ℓ * p := mul_dvd_mul_right (dvd_mul_right m ℓ) p
  let _ := T.fieldAlgebra K (dvd_mul_right m ℓ)
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  let _ := T.fieldAlgebra K (dvd_mul_right (m * ℓ) p)
  let _ := T.fieldAlgebra K hmp
  let _ := T.fieldAlgebra K ((dvd_mul_right m p).trans hmp)
  have := T.isScalarTower_fieldAlgebra K hmp
  have := T.isScalarTower_fieldAlgebra_fieldAlgebra K (dvd_mul_right m p) hmp
  have := T.isScalarTower_fieldAlgebra_fieldAlgebra K (dvd_mul_right m ℓ) (dvd_mul_right (m * ℓ) p)
  have := T.isCyclotomicExtension_mul_mul_comm K p m ℓ
  rw [extendedCyclotomicNumber_def, extendedCyclotomicNumber_def]
  exact (T.isPrimitiveRoot_zeta_mul_mul_comm K p m ℓ).norm_norm_one_sub_of_dvd
    (mul_right_comm m ℓ p ▸ hirr) (T.algebraMap_zeta_mul_mul_comm K p m ℓ) h

/-- **The tower relation** `N_{K(ζ_{mp})/K(ζ_m)}(c_{mp}) = c_m`, provided `Φ_{mp²}` is irreducible
over `K`. This is the norm compatibility of the family `c` in the `p`-direction; no Euler factor
appears. -/
theorem norm_extendedCyclotomicNumber_mul_self (hirr : Irreducible (cyclotomic (m * p * p) K)) :
    letI := T.fieldAlgebra K (dvd_mul_right m p)
    Algebra.norm (T.field K m) (T.extendedCyclotomicNumber K p (m * p)) =
      T.extendedCyclotomicNumber K p m :=
  T.norm_extendedCyclotomicNumber_mul_of_dvd K m hirr (dvd_mul_left p m)

/-- **The auxiliary-prime relation with the arithmetic Frobenius**: for a prime `ℓ` coprime to
`m` and to `p`, `N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) * σ_ℓ⁻¹(c_m) = c_m`, provided `Φ_{mℓp}` is
irreducible over `K`. Here `σ_ℓ ∈ Gal(K(ζ_m)/K)` is the arithmetic Frobenius `ζ_m ↦ ζ_m ^ ℓ`, whose
inverse is the image of `ℓ⁻¹ ∈ (ZMod m)ˣ` under `(IsCyclotomicExtension.autEquivPow _ h).symm`.
Multiplicatively, `N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) = c_m ^ (1 - σ_ℓ⁻¹)`. The case `m = 1` is
included: then `σ_ℓ = 1`, so `c_ℓ` has norm `1` down to `K(ζ_1) = K` whenever `c_1 ≠ 0`. -/
theorem norm_extendedCyclotomicNumber_mul_mul_autEquivPow_symm_inv_apply {ℓ : ℕ} [Fact ℓ.Prime]
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : Irreducible (cyclotomic m K))
    (hcop : ℓ.Coprime m) (hp : ℓ.Coprime p) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.field K m) (T.extendedCyclotomicNumber K p (m * ℓ)) *
        (IsCyclotomicExtension.autEquivPow (T.field K m) h).symm (ZMod.unitOfCoprime ℓ hcop)⁻¹
          (T.extendedCyclotomicNumber K p m) =
      T.extendedCyclotomicNumber K p m := by
  -- The same square as in `norm_extendedCyclotomicNumber_mul_of_dvd`.
  have hmp : m * p ∣ m * ℓ * p := mul_dvd_mul_right (dvd_mul_right m ℓ) p
  let _ := T.fieldAlgebra K (dvd_mul_right m ℓ)
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  let _ := T.fieldAlgebra K (dvd_mul_right (m * ℓ) p)
  let _ := T.fieldAlgebra K hmp
  let _ := T.fieldAlgebra K ((dvd_mul_right m p).trans hmp)
  have := T.isScalarTower_fieldAlgebra K (dvd_mul_right m p)
  have := T.isScalarTower_fieldAlgebra K hmp
  have := T.isScalarTower_fieldAlgebra_fieldAlgebra K (dvd_mul_right m p) hmp
  have := T.isScalarTower_fieldAlgebra_fieldAlgebra K (dvd_mul_right m ℓ) (dvd_mul_right (m * ℓ) p)
  have := T.isCyclotomicExtension_mul_mul_comm K p m ℓ
  rw [extendedCyclotomicNumber_def, extendedCyclotomicNumber_def]
  exact IsPrimitiveRoot.norm_norm_one_sub_mul_autEquivPow_symm_inv_apply
    (mul_right_comm m ℓ p ▸ hirr) (T.isPrimitiveRoot_zeta_mul_mul_comm K p m ℓ)
    (T.algebraMap_zeta_mul_mul_comm K p m ℓ) h (dvd_mul_right m p) (Nat.Coprime.mul_right hcop hp)

/-- **The auxiliary-prime relation as a quotient**: in the setting of
`norm_extendedCyclotomicNumber_mul_mul_autEquivPow_symm_inv_apply`,
`N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) = c_m / σ_ℓ⁻¹(c_m)` whenever `m * p ≠ 1`. -/
theorem norm_extendedCyclotomicNumber_mul_eq_div_autEquivPow_symm_inv_apply {ℓ : ℕ}
    [Fact ℓ.Prime] (hirr : Irreducible (cyclotomic (m * ℓ * p) K))
    (h : Irreducible (cyclotomic m K)) (hcop : ℓ.Coprime m) (hp : ℓ.Coprime p) (hmp : m * p ≠ 1) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.field K m) (T.extendedCyclotomicNumber K p (m * ℓ)) =
      T.extendedCyclotomicNumber K p m /
        (IsCyclotomicExtension.autEquivPow (T.field K m) h).symm (ZMod.unitOfCoprime ℓ hcop)⁻¹
          (T.extendedCyclotomicNumber K p m) :=
  eq_div_of_mul_eq (by simpa using T.extendedCyclotomicNumber_ne_zero K p m hmp)
    (T.norm_extendedCyclotomicNumber_mul_mul_autEquivPow_symm_inv_apply K m hirr h hcop hp)

/-- **The norm of `c_m` down to `K` is `Φ_{mp}(1)`**, when `Φ_{mp}` is irreducible over `K`. -/
theorem norm_extendedCyclotomicNumber (hirr : Irreducible (cyclotomic (m * p) K)) :
    Algebra.norm K (T.extendedCyclotomicNumber K p m) = (cyclotomic (m * p) K).eval 1 := by
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  have := T.isScalarTower_fieldAlgebra K (dvd_mul_right m p)
  rw [extendedCyclotomicNumber_def, Algebra.norm_norm,
    (T.isPrimitiveRoot_zeta K (m * p)).norm_one_sub_eq_eval_cyclotomic hirr]

/-- **The conductor-one value** `c_1 = p`, for a prime `p` with `Φ_p` irreducible over `K`. -/
theorem extendedCyclotomicNumber_one [Fact p.Prime] (hirr : Irreducible (cyclotomic p K)) :
    T.extendedCyclotomicNumber K p 1 = p := by
  -- `K(ζ_1) = K`, so `c_1` is the image of its own norm down to `K`, which is `Φ_p(1) = p`.
  obtain ⟨a, ha⟩ : (T.extendedCyclotomicNumber K p 1 : Ω) ∈ (⊥ : IntermediateField K Ω) :=
    T.field_one K ▸ (T.extendedCyclotomicNumber K p 1).property
  have hx : T.extendedCyclotomicNumber K p 1 = algebraMap K (T.field K 1) a := Subtype.ext ha.symm
  have hnorm := T.norm_extendedCyclotomicNumber K 1 (by rwa [one_mul])
  rw [one_mul, eval_one_cyclotomic_prime, hx, Algebra.norm_algebraMap,
    finrank_eq_one_iff.2 (T.field_one K), pow_one] at hnorm
  rw [hx, hnorm, map_natCast]

/-- **The `p`-power cyclotomic numbers have norm `p`**: `N_{K(ζ_{p^k})/K}(c_{p^k}) = p` for every
`k`, for a prime `p` with `Φ_{p^{k+1}}` irreducible over `K`. -/
theorem norm_extendedCyclotomicNumber_pow [Fact p.Prime] (k : ℕ)
    (hirr : Irreducible (cyclotomic (p ^ (k + 1)) K)) :
    Algebra.norm K (T.extendedCyclotomicNumber K p (p ^ k)) = p := by
  rw [T.norm_extendedCyclotomicNumber K _ (by rwa [← pow_succ]), ← pow_succ,
    eval_one_cyclotomic_prime_pow]

/-- **The cyclotomic family is not torsion**: when `K` has characteristic zero, no `c_{p^k}` is a
root of unity, since its norm down to `K` is `p`. In contrast, an individual `c_m` with `p ∤ m`
can be a root of unity. -/
theorem not_isOfFinOrder_extendedCyclotomicNumber_pow [CharZero K] [Fact p.Prime] (k : ℕ)
    (hirr : Irreducible (cyclotomic (p ^ (k + 1)) K)) :
    ¬IsOfFinOrder (T.extendedCyclotomicNumber K p (p ^ k)) := by
  intro h
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have := congrArg (Algebra.norm K) hpow
  rw [map_pow, map_one, T.norm_extendedCyclotomicNumber_pow K k hirr, ← Nat.cast_pow,
    Nat.cast_eq_one, Nat.pow_eq_one] at this
  have := (Fact.out : p.Prime).one_lt
  omega

/-! ### The real cyclotomic numbers

The norm of `c_m` to the real field `K(ζ_m + ζ_m⁻¹)` is the real cyclotomic number `c_m^+`. Since
the norms to the real fields commute with the norms between levels
(`TauCeti.CompatibleCyclotomicTower.norm_norm_realField_eq_norm_norm_field`) and with the Galois
action (`AlgEquiv.restrictNormal_norm`), the family `c^+` satisfies the same norm relations as
`c`. -/

variable (p) in
/-- The **real `p`-extended cyclotomic number** `c_m^+ = N_{K(ζ_m)/K(ζ_m + ζ_m⁻¹)}(c_m)` of a
compatible cyclotomic tower, an element of the real field `K(ζ_m + ζ_m⁻¹)`. Over `K = ℚ` it lies
in the maximal real subfield `ℚ(μ_m)^+`, the ray class field modulo `m`, while `c_m` lies in the
ray class field `ℚ(μ_m)` modulo `m∞`. For `m > 2` it is `c_m * σ(c_m)` for the automorphism `σ`
inverting `ζ_m`, and for `m ≤ 2` it is `c_m`. -/
def realExtendedCyclotomicNumber : T.realField K m :=
  Algebra.norm (T.realField K m) (T.extendedCyclotomicNumber K p m)

variable (p) in
theorem realExtendedCyclotomicNumber_def :
    T.realExtendedCyclotomicNumber K p m =
      Algebra.norm (T.realField K m) (T.extendedCyclotomicNumber K p m) :=
  (rfl)

variable {T K m} in
/-- **`c_m^+` for `m > 2`**: `c_m^+ = c_m * σ(c_m)` for every automorphism `σ` of `K(ζ_m) / K`
inverting `ζ_m`. -/
theorem algebraMap_realExtendedCyclotomicNumber_of_two_lt (hm : 2 < m)
    {σ : T.field K m ≃ₐ[K] T.field K m} (hσ : σ (T.zeta K m) = (T.zeta K m)⁻¹) :
    algebraMap (T.realField K m) (T.field K m) (T.realExtendedCyclotomicNumber K p m) =
      T.extendedCyclotomicNumber K p m * σ (T.extendedCyclotomicNumber K p m) :=
  algebraMap_norm_realField_of_two_lt hm hσ _

/-- **`c_m^+` for `m ≤ 2`**: then the real field is `K(ζ_m) = K` and `c_m^+ = c_m`. -/
theorem algebraMap_realExtendedCyclotomicNumber_of_le_two (hm : m ≤ 2) :
    algebraMap (T.realField K m) (T.field K m) (T.realExtendedCyclotomicNumber K p m) =
      T.extendedCyclotomicNumber K p m :=
  algebraMap_norm_realField_of_le_two hm _

/-- `c_m^+` is nonzero unless `m = p = 1`. -/
theorem realExtendedCyclotomicNumber_ne_zero (h : m * p ≠ 1) :
    T.realExtendedCyclotomicNumber K p m ≠ 0 :=
  Algebra.norm_ne_zero_iff.2 (T.extendedCyclotomicNumber_ne_zero K p m h)

/-- **The conductor-one value** `c_1^+ = c_1 = p`, for a prime `p` with `Φ_p` irreducible over
`K`. -/
theorem realExtendedCyclotomicNumber_one [Fact p.Prime] (hirr : Irreducible (cyclotomic p K)) :
    T.realExtendedCyclotomicNumber K p 1 = p :=
  (algebraMap (T.realField K 1) (T.field K 1)).injective (by
    rw [T.algebraMap_realExtendedCyclotomicNumber_of_le_two K 1 (by norm_num),
      T.extendedCyclotomicNumber_one K hirr, map_natCast])

/-- **The norm relation for `c^+` when `ℓ ∣ mp`**: if `ℓ` divides `m * p`, then
`N_{K(ζ_{mℓ} + ζ_{mℓ}⁻¹)/K(ζ_m + ζ_m⁻¹)}(c_{mℓ}^+) = c_m^+`, provided `Φ_{mℓp}` is irreducible over
`K`. For `ℓ = p` this is the tower relation
`TauCeti.CompatibleCyclotomicTower.norm_realExtendedCyclotomicNumber_mul_self`. -/
theorem norm_realExtendedCyclotomicNumber_mul_of_dvd {ℓ : ℕ} [NeZero ℓ]
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : ℓ ∣ m * p) :
    letI := T.realFieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.realField K m) (T.realExtendedCyclotomicNumber K p (m * ℓ)) =
      T.realExtendedCyclotomicNumber K p m := by
  let _ := T.fieldAlgebra K (dvd_mul_right m ℓ)
  rw [realExtendedCyclotomicNumber_def,
    T.norm_norm_realField_eq_norm_norm_field K (dvd_mul_right m ℓ),
    T.norm_extendedCyclotomicNumber_mul_of_dvd K m hirr h, realExtendedCyclotomicNumber_def]

/-- **The tower relation for `c^+`**:
`N_{K(ζ_{mp} + ζ_{mp}⁻¹)/K(ζ_m + ζ_m⁻¹)}(c_{mp}^+) = c_m^+`, provided `Φ_{mp²}` is irreducible
over `K`. -/
theorem norm_realExtendedCyclotomicNumber_mul_self
    (hirr : Irreducible (cyclotomic (m * p * p) K)) :
    letI := T.realFieldAlgebra K (dvd_mul_right m p)
    Algebra.norm (T.realField K m) (T.realExtendedCyclotomicNumber K p (m * p)) =
      T.realExtendedCyclotomicNumber K p m :=
  T.norm_realExtendedCyclotomicNumber_mul_of_dvd K m hirr (dvd_mul_left p m)

/-- **The auxiliary-prime relation for `c^+`**: for a prime `ℓ` coprime to `m` and to `p`,
`N_{K(ζ_{mℓ} + ζ_{mℓ}⁻¹)/K(ζ_m + ζ_m⁻¹)}(c_{mℓ}^+) * σ_ℓ⁻¹(c_m^+) = c_m^+`, provided `Φ_{mℓp}` is
irreducible over `K`. Here `σ_ℓ⁻¹` is the restriction to the real field of the inverse arithmetic
Frobenius `ζ_m ↦ ζ_m ^ ℓ'` (`ℓ * ℓ' ≡ 1 [MOD m]`) of `K(ζ_m)`. Multiplicatively,
`N(c_{mℓ}^+) = (c_m^+) ^ (1 - σ_ℓ⁻¹)`. -/
theorem norm_realExtendedCyclotomicNumber_mul_mul_restrictNormal_apply {ℓ : ℕ} [Fact ℓ.Prime]
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : Irreducible (cyclotomic m K))
    (hcop : ℓ.Coprime m) (hp : ℓ.Coprime p) :
    letI := T.realFieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.realField K m) (T.realExtendedCyclotomicNumber K p (m * ℓ)) *
        ((IsCyclotomicExtension.autEquivPow (T.field K m) h).symm
          (ZMod.unitOfCoprime ℓ hcop)⁻¹).restrictNormal (T.realField K m)
          (T.realExtendedCyclotomicNumber K p m) =
      T.realExtendedCyclotomicNumber K p m := by
  -- Apply the norm to the real field to the relation for `c`.
  let _ := T.fieldAlgebra K (dvd_mul_right m ℓ)
  have := congrArg (Algebra.norm (T.realField K m))
    (T.norm_extendedCyclotomicNumber_mul_mul_autEquivPow_symm_inv_apply K m hirr h hcop hp)
  rwa [map_mul, ← AlgEquiv.restrictNormal_norm,
    ← T.norm_norm_realField_eq_norm_norm_field K (dvd_mul_right m ℓ)] at this

/-- **The auxiliary-prime relation for `c^+` as a quotient**: in the setting of
`norm_realExtendedCyclotomicNumber_mul_mul_restrictNormal_apply`,
`N(c_{mℓ}^+) = c_m^+ / σ_ℓ⁻¹(c_m^+)` whenever `m * p ≠ 1`. -/
theorem norm_realExtendedCyclotomicNumber_mul_eq_div_restrictNormal_apply {ℓ : ℕ}
    [Fact ℓ.Prime] (hirr : Irreducible (cyclotomic (m * ℓ * p) K))
    (h : Irreducible (cyclotomic m K)) (hcop : ℓ.Coprime m) (hp : ℓ.Coprime p) (hmp : m * p ≠ 1) :
    letI := T.realFieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.realField K m) (T.realExtendedCyclotomicNumber K p (m * ℓ)) =
      T.realExtendedCyclotomicNumber K p m /
        ((IsCyclotomicExtension.autEquivPow (T.field K m) h).symm
          (ZMod.unitOfCoprime ℓ hcop)⁻¹).restrictNormal (T.realField K m)
          (T.realExtendedCyclotomicNumber K p m) :=
  eq_div_of_mul_eq (by simpa using T.realExtendedCyclotomicNumber_ne_zero K m hmp)
    (T.norm_realExtendedCyclotomicNumber_mul_mul_restrictNormal_apply K m hirr h hcop hp)

/-! ### The smoothed cyclotomic numbers

For an automorphism `σ` of `K(ζ_m) / K`, the quotient `σ(c_m) / c_m` is the smoothing
`c_m ^ (σ - 1)` of `c_m`. When `σ` raises `ζ_m` to the power `a`, `p ∣ m` and `Φ_{mp}` is
irreducible over `K`, it is the cyclotomic ratio `(ζ_m ^ a - 1) / (ζ_m - 1)`. Unless `m = p = 1` it
is a unit of the integral closure of `ℤ`, with no irreducibility hypothesis. When `Φ_{mℓp}` is
irreducible over `K`, the smoothed numbers attached to an automorphism of `K(ζ_{mℓ}) / K` and to its
restriction to `K(ζ_m)` satisfy the same norm relations as `c`, since the norm commutes with
restriction. By `TauCeti.CompatibleCyclotomicTower.restrictNormal_eq_of_apply_zeta`, this covers
the automorphisms raising `ζ_{mℓ}` and `ζ_m` to the same power `a`. -/

/-- **The smoothed number when `p ∣ m`.** If `p` divides `m` and `σ` is an automorphism of
`K(ζ_m) / K` with `σ ζ_m = ζ_m ^ a`, then `σ(c_m) / c_m` is the cyclotomic ratio
`(ζ_m ^ a - 1) / (ζ_m - 1)`, provided `Φ_{mp}` is irreducible over `K`. For `m = p ^ n` this is the
smoothed unit `c_n(a) = (ζ_{p^n} ^ a - 1) / (ζ_{p^n} - 1)` of Rodrigues Jacinto and Williams. -/
theorem apply_extendedCyclotomicNumber_div_eq_cyclotomicRatio_of_dvd
    (hirr : Irreducible (cyclotomic (m * p) K)) (h : p ∣ m)
    {σ : T.field K m ≃ₐ[K] T.field K m} {a : ℕ} (hσ : σ (T.zeta K m) = T.zeta K m ^ a) :
    σ (T.extendedCyclotomicNumber K p m) / T.extendedCyclotomicNumber K p m =
      cyclotomicRatio (T.zeta K m) a := by
  rw [T.extendedCyclotomicNumber_of_dvd K m hirr h, map_sub, map_one, hσ,
    cyclotomicRatio_eq_one_sub_div]

/-- **The smoothed numbers are integral**: `σ(c_m) / c_m` is integral over `ℤ` for every
automorphism `σ` of `K(ζ_m) / K`. No irreducibility of a cyclotomic polynomial is needed. -/
theorem isIntegral_apply_extendedCyclotomicNumber_div (σ : T.field K m ≃ₐ[K] T.field K m) :
    IsIntegral ℤ (σ (T.extendedCyclotomicNumber K p m) / T.extendedCyclotomicNumber K p m) := by
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  have := T.isScalarTower_fieldAlgebra K (dvd_mul_right m p)
  -- Lift `σ` to `τ` on `K(ζ_{mp})`: then `σ(c_m) / c_m = N((1 - τ ζ_{mp}) / (1 - ζ_{mp}))`.
  set τ := σ.liftNormal (T.field K (m * p))
  have hτ : τ (T.zeta K (m * p)) ^ (m * p) = 1 := by
    rw [← map_pow, (T.isPrimitiveRoot_zeta K (m * p)).pow_eq_one, map_one]
  have key : σ (T.extendedCyclotomicNumber K p m) / T.extendedCyclotomicNumber K p m =
      Algebra.norm (T.field K m) ((1 - τ (T.zeta K (m * p))) / (1 - T.zeta K (m * p))) := by
    rw [extendedCyclotomicNumber_def, ← AlgEquiv.norm_liftNormal_apply, Algebra.norm_div, map_sub,
      map_one]
  rw [key]
  exact Algebra.isIntegral_norm _
    ((T.isPrimitiveRoot_zeta K (m * p)).isIntegral_one_sub_div_one_sub hτ)

open scoped NumberField in
/-- **The smoothed numbers are units**: unless `m = p = 1`, for every automorphism `σ` of
`K(ζ_m) / K` the quotient `σ(c_m) / c_m` is the value of a unit of the ring of integers
`𝓞 K(ζ_m)`, the integral closure of `ℤ` in `K(ζ_m)`. -/
theorem exists_unit_eq_apply_extendedCyclotomicNumber_div (h : m * p ≠ 1)
    (σ : T.field K m ≃ₐ[K] T.field K m) :
    ∃ u : (𝓞 (T.field K m))ˣ, ((u : 𝓞 (T.field K m)) : T.field K m) =
      σ (T.extendedCyclotomicNumber K p m) / T.extendedCyclotomicNumber K p m := by
  set c := T.extendedCyclotomicNumber K p m
  have hc : c ≠ 0 := T.extendedCyclotomicNumber_ne_zero K p m h
  have hσc : σ c ≠ 0 := (map_ne_zero σ).2 hc
  -- The inverse `c / σ(c)` is the image under `σ` of the smoothing of `c` by `σ⁻¹`.
  have hinv : (σ c / c)⁻¹ = σ (σ.symm c / c) := by
    rw [map_div₀, σ.apply_symm_apply, inv_div]
  have hinvint : IsIntegral ℤ (σ (σ.symm c / c)) :=
    (T.isIntegral_apply_extendedCyclotomicNumber_div K m σ.symm).map (σ.toAlgHom.restrictScalars ℤ)
  obtain ⟨u, hu⟩ := (IsIntegralClosure.mem_range_unitsMap_algebraMap_iff ℤ
    (A := 𝓞 (T.field K m)) (x := Units.mk0 _ (div_ne_zero hσc hc))).2
    ⟨T.isIntegral_apply_extendedCyclotomicNumber_div K m σ, by
      rwa [Units.val_inv_eq_inv_val, Units.val_mk0, hinv]⟩
  exact ⟨u, by simpa using congrArg Units.val hu⟩

/-- **The norm relation for the smoothed numbers when `ℓ ∣ mp`.** Let `τ` be an automorphism of
`K(ζ_{mℓ}) / K` whose restriction to `K(ζ_m)` is `σ`, for instance the automorphisms raising
`ζ_{mℓ}` and `ζ_m` to the same power `a` (by
`TauCeti.CompatibleCyclotomicTower.restrictNormal_eq_of_apply_zeta`). If `ℓ` divides `m * p`, then
`N_{K(ζ_{mℓ})/K(ζ_m)}(τ(c_{mℓ}) / c_{mℓ}) = σ(c_m) / c_m`, provided `Φ_{mℓp}` is irreducible over
`K`. For `ℓ = p` this is the tower relation of the smoothed numbers. -/
theorem norm_apply_extendedCyclotomicNumber_div_of_dvd {ℓ : ℕ} [NeZero ℓ]
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : ℓ ∣ m * p)
    {τ : T.field K (m * ℓ) ≃ₐ[K] T.field K (m * ℓ)} {σ : T.field K m ≃ₐ[K] T.field K m}
    (hτσ : letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
      haveI := T.isScalarTower_fieldAlgebra K (dvd_mul_right m ℓ)
      τ.restrictNormal (T.field K m) = σ) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.field K m)
        (τ (T.extendedCyclotomicNumber K p (m * ℓ)) / T.extendedCyclotomicNumber K p (m * ℓ)) =
      σ (T.extendedCyclotomicNumber K p m) / T.extendedCyclotomicNumber K p m := by
  let _ := T.fieldAlgebra K (dvd_mul_right m ℓ)
  have := T.isScalarTower_fieldAlgebra K (dvd_mul_right m ℓ)
  rw [Algebra.norm_div, ← AlgEquiv.restrictNormal_norm, hτσ,
    T.norm_extendedCyclotomicNumber_mul_of_dvd K m hirr h]

/-- **The auxiliary-prime relation for the smoothed numbers.** Let `τ` be an automorphism of
`K(ζ_{mℓ}) / K` whose restriction to `K(ζ_m)` is `σ`, for instance the automorphisms raising
`ζ_{mℓ}` and `ζ_m` to the same power `a`, and write `s_m = σ(c_m) / c_m`. For a prime `ℓ` coprime
to `m` and to `p`, `N_{K(ζ_{mℓ})/K(ζ_m)}(s_{mℓ}) * σ_ℓ⁻¹(s_m) = s_m`, provided `Φ_{mℓp}` is
irreducible over `K`. Here `σ_ℓ ∈ Gal(K(ζ_m)/K)` is the arithmetic Frobenius `ζ_m ↦ ζ_m ^ ℓ`,
as in `norm_extendedCyclotomicNumber_mul_mul_autEquivPow_symm_inv_apply`. Multiplicatively,
`N(s_{mℓ}) = s_m ^ (1 - σ_ℓ⁻¹)`. -/
theorem norm_apply_extendedCyclotomicNumber_div_mul_autEquivPow_symm_inv_apply {ℓ : ℕ}
    [Fact ℓ.Prime] (hirr : Irreducible (cyclotomic (m * ℓ * p) K))
    (h : Irreducible (cyclotomic m K)) (hcop : ℓ.Coprime m) (hp : ℓ.Coprime p)
    {τ : T.field K (m * ℓ) ≃ₐ[K] T.field K (m * ℓ)} {σ : T.field K m ≃ₐ[K] T.field K m}
    (hτσ : letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
      haveI := T.isScalarTower_fieldAlgebra K (dvd_mul_right m ℓ)
      τ.restrictNormal (T.field K m) = σ) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.field K m)
          (τ (T.extendedCyclotomicNumber K p (m * ℓ)) / T.extendedCyclotomicNumber K p (m * ℓ)) *
        (IsCyclotomicExtension.autEquivPow (T.field K m) h).symm (ZMod.unitOfCoprime ℓ hcop)⁻¹
          (σ (T.extendedCyclotomicNumber K p m) / T.extendedCyclotomicNumber K p m) =
      σ (T.extendedCyclotomicNumber K p m) / T.extendedCyclotomicNumber K p m := by
  let _ := T.fieldAlgebra K (dvd_mul_right m ℓ)
  have := T.isScalarTower_fieldAlgebra K (dvd_mul_right m ℓ)
  set φ := (IsCyclotomicExtension.autEquivPow (T.field K m) h).symm (ZMod.unitOfCoprime ℓ hcop)⁻¹
  have hrel := T.norm_extendedCyclotomicNumber_mul_mul_autEquivPow_symm_inv_apply K m hirr h hcop hp
  -- `σ` commutes with `φ`, since `Gal(K(ζ_m) / K)` is abelian.
  have hcomm : σ (φ (T.extendedCyclotomicNumber K p m)) =
      φ (σ (T.extendedCyclotomicNumber K p m)) := by
    have := IsCyclotomicExtension.isMulCommutative {m} K (T.field K m)
    rw [← AlgEquiv.mul_apply, mul_comm' σ φ, AlgEquiv.mul_apply]
  -- Both sides are `σ(N(c_{mℓ}) * φ(c_m)) / (N(c_{mℓ}) * φ(c_m))`.
  rw [Algebra.norm_div, ← AlgEquiv.restrictNormal_norm, hτσ, map_div₀, div_mul_div_comm,
    ← hcomm, ← map_mul, hrel]

/-- **The auxiliary-prime relation for the smoothed numbers as a quotient**: in the setting of
`norm_apply_extendedCyclotomicNumber_div_mul_autEquivPow_symm_inv_apply`,
`N_{K(ζ_{mℓ})/K(ζ_m)}(s_{mℓ}) = s_m / σ_ℓ⁻¹(s_m)` for `s_m = σ(c_m) / c_m`, whenever `m * p ≠ 1`. -/
theorem norm_apply_extendedCyclotomicNumber_div_eq_div_autEquivPow_symm_inv_apply {ℓ : ℕ}
    [Fact ℓ.Prime] (hirr : Irreducible (cyclotomic (m * ℓ * p) K))
    (h : Irreducible (cyclotomic m K)) (hcop : ℓ.Coprime m) (hp : ℓ.Coprime p) (hmp : m * p ≠ 1)
    {τ : T.field K (m * ℓ) ≃ₐ[K] T.field K (m * ℓ)} {σ : T.field K m ≃ₐ[K] T.field K m}
    (hτσ : letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
      haveI := T.isScalarTower_fieldAlgebra K (dvd_mul_right m ℓ)
      τ.restrictNormal (T.field K m) = σ) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.field K m)
        (τ (T.extendedCyclotomicNumber K p (m * ℓ)) / T.extendedCyclotomicNumber K p (m * ℓ)) =
      σ (T.extendedCyclotomicNumber K p m) / T.extendedCyclotomicNumber K p m /
        (IsCyclotomicExtension.autEquivPow (T.field K m) h).symm (ZMod.unitOfCoprime ℓ hcop)⁻¹
          (σ (T.extendedCyclotomicNumber K p m) / T.extendedCyclotomicNumber K p m) := by
  have hc := T.extendedCyclotomicNumber_ne_zero K p m hmp
  refine eq_div_of_mul_eq ?_
    (T.norm_apply_extendedCyclotomicNumber_div_mul_autEquivPow_symm_inv_apply K m hirr h hcop hp
      hτσ)
  rw [_root_.map_ne_zero]
  exact div_ne_zero ((map_ne_zero σ).2 hc) hc

end TauCeti.CompatibleCyclotomicTower

namespace TauCeti.CompatibleCyclotomicTower

/-! ### The real cyclotomic numbers in `ℂ` -/

open ComplexConjugate

variable (T : CompatibleCyclotomicTower ℂ) {K : Type*} [Field K] [Algebra K ℂ] (p : ℕ) [NeZero p]
  {m : ℕ} [NeZero m]

/-- **`c_m^+` is a squared absolute value**: for a compatible cyclotomic tower in `ℂ` over a field
`K` whose image in `ℂ` is real (for instance `K = ℚ`) and `m > 2`, `c_m^+ = c_m * conj(c_m)`. -/
theorem coe_realExtendedCyclotomicNumber_eq_mul_conj
    (hK : ∀ a : K, conj (algebraMap K ℂ a) = algebraMap K ℂ a) (hm : 2 < m) :
    ((T.realExtendedCyclotomicNumber K p m : T.realField K m) : ℂ) =
      T.extendedCyclotomicNumber K p m * conj (T.extendedCyclotomicNumber K p m : ℂ) :=
  T.coe_norm_realField_eq_mul_conj hK hm _

open scoped ComplexOrder in
/-- **`c_m^+` is a positive real number** for `m > 2`, under the hypotheses of
`TauCeti.CompatibleCyclotomicTower.coe_realExtendedCyclotomicNumber_eq_mul_conj`. -/
theorem coe_realExtendedCyclotomicNumber_pos
    (hK : ∀ a : K, conj (algebraMap K ℂ a) = algebraMap K ℂ a) (hm : 2 < m) :
    0 < ((T.realExtendedCyclotomicNumber K p m : T.realField K m) : ℂ) := by
  have hne : (T.extendedCyclotomicNumber K p m : ℂ) ≠ 0 := by
    have := T.extendedCyclotomicNumber_ne_zero K p m (by have := NeZero.pos p; nlinarith)
    exact_mod_cast this
  rw [T.coe_realExtendedCyclotomicNumber_eq_mul_conj p hK hm, Complex.mul_conj]
  exact Complex.zero_lt_real.2 (Complex.normSq_pos.2 hne)

end TauCeti.CompatibleCyclotomicTower

/-! For `p = 3`, `c_1 = 3`; for `p = 5`, `c_5 = 1 - ζ_5` and `c_3 = -ζ_3`, a root of unity. -/

section Examples

variable {Ω : Type*} [Field Ω] [CharZero Ω] (T : TauCeti.CompatibleCyclotomicTower Ω)

example : T.extendedCyclotomicNumber ℚ 3 1 = 3 :=
  T.extendedCyclotomicNumber_one ℚ (cyclotomic.irreducible_rat (by norm_num))

example : T.extendedCyclotomicNumber ℚ 5 5 = 1 - T.zeta ℚ 5 :=
  T.extendedCyclotomicNumber_of_dvd ℚ 5 (cyclotomic.irreducible_rat (by norm_num)) dvd_rfl

example : T.extendedCyclotomicNumber ℚ 5 3 = -T.zeta ℚ 3 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := T.extendedCyclotomicNumber_mul_one_sub_pow_of_not_dvd ℚ (p := 5) 3
    (cyclotomic.irreducible_rat (by norm_num)) (by norm_num) (p' := 2) (by decide)
  have hζ := T.isPrimitiveRoot_zeta ℚ 3
  have hne : 1 - T.zeta ℚ 3 ≠ 0 := sub_ne_zero.2 (hζ.ne_one (by norm_num)).symm
  apply mul_right_cancel₀ hne
  -- Multiply `c_3 * (1 - ζ_3 ^ 2) = 1 - ζ_3` by `-ζ_3` and use `ζ_3 ^ 3 = 1`.
  linear_combination (-T.zeta ℚ 3) * h - T.extendedCyclotomicNumber ℚ 5 3 * hζ.pow_eq_one

/-! For `p = 5`, `m = 1` and `ℓ = 2`, the Frobenius `σ_2` of `K(ζ_1) = ℚ` is trivial, so the
auxiliary-prime relation says that `c_2` has norm `1`. -/

example :
    letI := T.fieldAlgebra ℚ (dvd_mul_right 1 2)
    Algebra.norm (T.field ℚ 1) (T.extendedCyclotomicNumber ℚ 5 (1 * 2)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne := T.extendedCyclotomicNumber_ne_zero ℚ 5 1 (by norm_num)
  rw [T.norm_extendedCyclotomicNumber_mul_eq_div_autEquivPow_symm_inv_apply ℚ 1
      (cyclotomic.irreducible_rat (by norm_num)) (cyclotomic.irreducible_rat one_pos)
      (Nat.coprime_one_right 2) (by norm_num) (by norm_num),
    Subsingleton.elim (ZMod.unitOfCoprime 2 _)⁻¹ 1, map_one, AlgEquiv.one_apply, div_self hne]

/-! For `p = 3`, the real numbers are `c_1^+ = c_1 = 3` and
`c_3^+ = (1 - ζ_3) * (1 - ζ_3⁻¹) = 3`, although `c_3 = 1 - ζ_3` is not rational. -/

example : T.realExtendedCyclotomicNumber ℚ 3 1 = 3 :=
  T.realExtendedCyclotomicNumber_one ℚ (cyclotomic.irreducible_rat (by norm_num))

example : ((T.realExtendedCyclotomicNumber ℚ 3 3 : T.realField ℚ 3) : Ω) = 3 := by
  have h3 : Irreducible (cyclotomic 3 ℚ) := cyclotomic.irreducible_rat (by norm_num)
  have hζ := T.isPrimitiveRoot_zeta ℚ 3
  -- The automorphism attached to `-1 ∈ (ℤ/3ℤ)ˣ` inverts `ζ_3`.
  have hσ := IsCyclotomicExtension.autEquivPow_symm_apply_eq_zpow h3 (u := -1) (a := -1)
    (by simp) hζ.pow_eq_one
  rw [zpow_neg_one] at hσ
  have h := T.algebraMap_realExtendedCyclotomicNumber_of_two_lt (p := 3) (by norm_num) hσ
  rw [T.extendedCyclotomicNumber_of_dvd ℚ 3 (cyclotomic.irreducible_rat (by norm_num)) dvd_rfl,
    map_sub, map_one, hσ] at h
  -- `ζ_3⁻¹ = ζ_3 ^ 2` and `1 + ζ_3 + ζ_3 ^ 2 = 0`.
  have hinv : (T.zeta ℚ 3)⁻¹ = T.zeta ℚ 3 ^ 2 :=
    (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hζ.pow_eq_one])).symm
  have hsum : 1 + T.zeta ℚ 3 + T.zeta ℚ 3 ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hζ.geom_sum_eq_zero (by norm_num)
  have h3' : (1 - T.zeta ℚ 3) * (1 - (T.zeta ℚ 3)⁻¹) = 3 := by
    rw [hinv]
    linear_combination hζ.pow_eq_one - hsum
  rw [← T.coe_algebraMap_realField, h, h3']
  norm_cast

/-! For `p = 5`, `m = 5` and `σ ζ_5 = ζ_5 ^ 2`, the smoothed number `σ(c_5) / c_5` is `1 + ζ_5`,
which has rational norm `1` and infinite order; for `σ ζ_5 = ζ_5 ^ 4` it is the root of unity
`-ζ_5⁻¹`, although `4 > 1`. -/

example {σ : T.field ℚ 5 ≃ₐ[ℚ] T.field ℚ 5} (hσ : σ (T.zeta ℚ 5) = T.zeta ℚ 5 ^ 2) :
    σ (T.extendedCyclotomicNumber ℚ 5 5) / T.extendedCyclotomicNumber ℚ 5 5 = 1 + T.zeta ℚ 5 := by
  rw [T.apply_extendedCyclotomicNumber_div_eq_cyclotomicRatio_of_dvd ℚ 5
      (cyclotomic.irreducible_rat (by norm_num)) dvd_rfl hσ,
    TauCeti.cyclotomicRatio_eq_geom_sum ((T.isPrimitiveRoot_zeta ℚ 5).ne_one (by norm_num))]
  simp [Finset.sum_range_succ]

example {σ : T.field ℚ 5 ≃ₐ[ℚ] T.field ℚ 5} (hσ : σ (T.zeta ℚ 5) = T.zeta ℚ 5 ^ 4) :
    σ (T.extendedCyclotomicNumber ℚ 5 5) / T.extendedCyclotomicNumber ℚ 5 5 =
      -(T.zeta ℚ 5)⁻¹ := by
  have hζ := T.isPrimitiveRoot_zeta ℚ 5
  have h1 : T.zeta ℚ 5 - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one (by norm_num))
  have h0 : T.zeta ℚ 5 ≠ 0 := hζ.ne_zero (by norm_num)
  rw [T.apply_extendedCyclotomicNumber_div_eq_cyclotomicRatio_of_dvd ℚ 5
      (cyclotomic.irreducible_rat (by norm_num)) dvd_rfl hσ, TauCeti.cyclotomicRatio_def,
    div_eq_iff h1]
  field_simp
  linear_combination hζ.pow_eq_one

/-! For `p = ℓ = m = 5`, automorphisms raising `ζ_25` and `ζ_5` to the same power `a` satisfy the
tower relation of the smoothed numbers, since the first restricts to the second. -/

example {τ : T.field ℚ (5 * 5) ≃ₐ[ℚ] T.field ℚ (5 * 5)} {σ : T.field ℚ 5 ≃ₐ[ℚ] T.field ℚ 5}
    {a : ℕ} (hτ : τ (T.zeta ℚ (5 * 5)) = T.zeta ℚ (5 * 5) ^ a)
    (hσ : σ (T.zeta ℚ 5) = T.zeta ℚ 5 ^ a) :
    letI := T.fieldAlgebra ℚ (dvd_mul_right 5 5)
    Algebra.norm (T.field ℚ 5)
        (τ (T.extendedCyclotomicNumber ℚ 5 (5 * 5)) / T.extendedCyclotomicNumber ℚ 5 (5 * 5)) =
      σ (T.extendedCyclotomicNumber ℚ 5 5) / T.extendedCyclotomicNumber ℚ 5 5 :=
  T.norm_apply_extendedCyclotomicNumber_div_of_dvd ℚ 5 (cyclotomic.irreducible_rat (by norm_num))
    (dvd_mul_right 5 5) (T.restrictNormal_eq_of_apply_zeta ℚ (dvd_mul_right 5 5) hτ hσ)

end Examples
