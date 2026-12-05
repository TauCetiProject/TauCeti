/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.NumberTheory.Cyclotomic.CompatibleTower
public import TauCeti.NumberTheory.Cyclotomic.DistributionRelation

import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.NumberTheory.Cyclotomic.NormRelation
import TauCeti.RingTheory.Norm.Basic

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
  `c_m * (1 - ζ_m ^ p') = 1 - ζ_m`, so for `m > 1` the number `c_m` is `(1 - ζ_m) ^ (1 - σ_p⁻¹)`
  where `σ_p` is the exponent-`p` automorphism `ζ_m ↦ ζ_m ^ p` (the arithmetic Frobenius over `ℚ`,
  or at a prime of `K` with residue cardinality `p`); this is how the extra norm loses information
  when `p ∤ m`, and it can make an individual `c_m` a root of unity;
* `c_1 = p` for `p` prime (when `Φ_p` is irreducible over `K`), and `c_2 = 1` when `p` has an odd
  prime divisor (and `Φ_{2p}` is irreducible over `K`).

When the relevant cyclotomic polynomials are irreducible over `K` (for instance `K = ℚ`), the
family `(c_m)_m` satisfies the norm relations of an Euler system with Euler polynomial `1 - X`:

* `N_{K(ζ_{mp})/K(ζ_m)}(c_{mp}) = c_m` for every `m ≥ 1` (provided `Φ_{mp^2}` is irreducible over
  `K`), and more generally `N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) = c_m` whenever `ℓ ∣ mp` and `Φ_{mℓp}` is
  irreducible over `K`;
* `N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) * σ_ℓ⁻¹(c_m) = c_m` for every prime `ℓ` coprime to `mp` (for
  `mp > 1`, `N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) = c_m / σ_ℓ⁻¹(c_m)`), including `m = 1`, provided
  `Φ_{mℓp}` is irreducible over `K` (which also implies `Φ_m` is irreducible over `K`); here
  `σ_ℓ⁻¹` is the inverse of the exponent-`ℓ` automorphism `ζ_m ↦ ζ_m ^ ℓ` on `K(ζ_m)` (the inverse
  arithmetic Frobenius over `ℚ`, or at a prime of `K` with residue cardinality `ℓ`).

When `Φ_{mp}` is irreducible over `K`, the norm of `c_m` down to `K` is `Φ_{mp}(1)`. In particular
`N_{K(ζ_{p^k})/K}(c_{p^k}) = p` whenever `Φ_{p^{k+1}}` is irreducible over `K`, so when `K` has
characteristic zero none of those numbers `c_{p^k}` is a root of unity: unlike the torsion numbers
`(ζ⁻¹ - 1) / (ζ - 1) = -ζ⁻¹`, the family `c` is not torsion.

## Main definitions

* `TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber`: the number `c_m ∈ K(ζ_m)`.

## Main results

* `TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber_of_dvd`: `c_m = 1 - ζ_m` if
  `p ∣ m` (when `Φ_{mp}` is irreducible over `K`).
* `TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber_mul_one_sub_pow_of_not_dvd`:
  `c_m * (1 - ζ_m ^ p') = 1 - ζ_m` if `p` is a prime not dividing `m` (when `Φ_{mp}` is irreducible
  over `K`).
* `TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber_eq_of_field_eq_bot`:
  `c_m = Φ_{mp}(1)` when `K(ζ_m) = K` and `Φ_{mp}` is irreducible over `K`.
* `TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber_one`: `c_1 = p` (for prime `p` with
  `Φ_p` irreducible over `K`).
* `TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber_two`: `c_2 = 1` when `p` has an odd
  prime divisor (with `Φ_{2p}` irreducible over `K`).
* `TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber_ne_zero`: `c_m ≠ 0` unless
  `m = p = 1`.
* `TauCeti.CompatibleCyclotomicTower.norm_zeta_mul_sub_one`: Rubin's normalization
  `N(ζ_{mp} - 1) = (-1) ^ [K(ζ_{mp}) : K(ζ_m)] * c_m`.
* `TauCeti.CompatibleCyclotomicTower.norm_extendedCyclotomicNumber`:
  `N_{K(ζ_m)/K}(c_m) = Φ_{mp}(1)` (when `Φ_{mp}` is irreducible over `K`).
* `TauCeti.CompatibleCyclotomicTower.not_isOfFinOrder_extendedCyclotomicNumber_pow`: `c_{p^k}`
  is not a root of unity (when `CharZero K`, `p` is prime, and `Φ_{p^{k+1}}` is irreducible over
  `K`).
* `TauCeti.CompatibleCyclotomicTower.norm_extendedCyclotomicNumber_mul`:
  `N_{K(ζ_{mp})/K(ζ_m)}(c_{mp}) = c_m` (when `Φ_{mp^2}` is irreducible over `K`).
* `TauCeti.CompatibleCyclotomicTower.norm_extendedCyclotomicNumber_mul_of_dvd`:
  `N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) = c_m` when `ℓ ∣ mp` (and `Φ_{mℓp}` is irreducible over `K`).
* `CompatibleCyclotomicTower.norm_extendedCyclotomicNumber_mul_autEquivPow_symm_inv_apply` and
  `CompatibleCyclotomicTower.norm_extendedCyclotomicNumber_mul_eq_div_autEquivPow_symm_inv_apply`:
  the auxiliary-prime norm relation with the inverse of the exponent-`ℓ` automorphism
  `ζ_m ↦ ζ_m ^ ℓ` (the inverse arithmetic Frobenius over `ℚ`, or at a prime of `K` with residue
  cardinality `ℓ`) when `ℓ` is prime to `mp` and `Φ_{mℓp}` is irreducible over `K`.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Chapter III, §2.1 and Remark 2.1.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  arXiv:2309.15692v2, §10.5.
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
the image of `ζ_m` under the inverse of the exponent-`p` automorphism `ζ_m ↦ ζ_m ^ p` (which equals
the inverse arithmetic Frobenius over `ℚ`, or at a prime of `K` with residue cardinality `p`), so
for `m > 1` this says `c_m = (1 - ζ_m) ^ (1 - σ_p⁻¹)`. -/
theorem extendedCyclotomicNumber_mul_one_sub_pow_of_not_dvd [Fact p.Prime]
    (hirr : Irreducible (cyclotomic (m * p) K)) (h : ¬p ∣ m) {p' : ℕ} (hp' : p * p' ≡ 1 [MOD m]) :
    T.extendedCyclotomicNumber K p m * (1 - T.zeta K m ^ p') = 1 - T.zeta K m := by
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  have := T.isScalarTower_fieldAlgebra K (dvd_mul_right m p)
  exact (T.isPrimitiveRoot_zeta K (m * p)).norm_one_sub_mul_one_sub_pow_of_not_dvd hirr
    (by rw [T.algebraMap_zeta K, Nat.mul_div_cancel_left p (NeZero.pos m)]) h hp'

/-- **The norm of `c_m` down to `K` is `Φ_{mp}(1)`**, when `Φ_{mp}` is irreducible over `K`. -/
theorem norm_extendedCyclotomicNumber (hirr : Irreducible (cyclotomic (m * p) K)) :
    Algebra.norm K (T.extendedCyclotomicNumber K p m) = (cyclotomic (m * p) K).eval 1 := by
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  have := T.isScalarTower_fieldAlgebra K (dvd_mul_right m p)
  rw [extendedCyclotomicNumber_def, Algebra.norm_norm,
    (T.isPrimitiveRoot_zeta K (m * p)).norm_one_sub_eq_eval_cyclotomic hirr]

/-- **Value when `K(ζ_m) = K`**: `c_m = Φ_{mp}(1)`, when `Φ_{mp}` is irreducible over `K`. -/
theorem extendedCyclotomicNumber_eq_of_field_eq_bot (hbot : T.field K m = ⊥)
    (hirr : Irreducible (cyclotomic (m * p) K)) :
    T.extendedCyclotomicNumber K p m =
      algebraMap K (T.field K m) ((cyclotomic (m * p) K).eval 1) := by
  have hfin : Module.finrank K (T.field K m) = 1 := finrank_eq_one_iff.2 hbot
  have h : algebraMap K (T.field K m) (Algebra.norm K (T.extendedCyclotomicNumber K p m)) =
      T.extendedCyclotomicNumber K p m :=
    Algebra.algebraMap_norm_of_finrank_eq_one hfin _
  rw [← h, T.norm_extendedCyclotomicNumber K m hirr]

/-- **The conductor-one value** `c_1 = p`, for a prime `p` with `Φ_p` irreducible over `K`. -/
theorem extendedCyclotomicNumber_one [Fact p.Prime] (hirr : Irreducible (cyclotomic p K)) :
    T.extendedCyclotomicNumber K p 1 = p := by
  rw [T.extendedCyclotomicNumber_eq_of_field_eq_bot K 1 (T.field_one K) (by rwa [one_mul]),
    one_mul, eval_one_cyclotomic_prime, map_natCast]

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

/-- **The conductor-two value** `c_2 = 1`, when `p` has an odd prime divisor and `Φ_{2p}` is
irreducible over `K`. -/
theorem extendedCyclotomicNumber_two (hp : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ p)
    (hirr : Irreducible (cyclotomic (2 * p) K)) :
    T.extendedCyclotomicNumber K p 2 = 1 := by
  obtain ⟨q₀, hq₀, hq₀2, hq₀p⟩ := hp
  have hnp : ∀ {q : ℕ}, q.Prime → ∀ k : ℕ, q ^ k ≠ 2 * p := fun {q} hq k hk ↦ by
    have h2q : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1
      (Nat.prime_two.dvd_of_dvd_pow (hk ▸ dvd_mul_right 2 p))
    have hq₀q : q₀ = q := (Nat.prime_dvd_prime_iff_eq hq₀ hq).1
      (hq₀.dvd_of_dvd_pow (hk ▸ dvd_mul_of_dvd_right hq₀p 2))
    exact hq₀2 (hq₀q.trans h2q.symm)
  rw [T.extendedCyclotomicNumber_eq_of_field_eq_bot K 2 (T.field_two K) hirr,
    eval_one_cyclotomic_not_prime_pow hnp, map_one]

section NormRelations

variable {ℓ : ℕ} [NeZero ℓ]

private local instance : Algebra (T.field K m) (T.field K (m * ℓ)) :=
  T.fieldAlgebra K (dvd_mul_right m ℓ)

private local instance : Algebra (T.field K (m * ℓ)) (T.field K (m * ℓ * p)) :=
  T.fieldAlgebra K (dvd_mul_right (m * ℓ) p)

private local instance : Algebra (T.field K m) (T.field K (m * p)) :=
  T.fieldAlgebra K (dvd_mul_right m p)

private local instance : Algebra (T.field K m) (T.field K (m * ℓ * p)) :=
  T.fieldAlgebra K (dvd_mul_of_dvd_left (dvd_mul_right m ℓ) p)

private local instance : Algebra (T.field K (m * p)) (T.field K (m * ℓ * p)) :=
  T.fieldAlgebra K ⟨ℓ, (Nat.mul_right_comm m p ℓ).symm⟩

private local instance : IsScalarTower (T.field K m) (T.field K (m * ℓ)) (T.field K (m * ℓ * p)) :=
  IsScalarTower.of_algebraMap_eq' rfl

private local instance : IsScalarTower (T.field K m) (T.field K (m * p)) (T.field K (m * ℓ * p)) :=
  IsScalarTower.of_algebraMap_eq' rfl

private local instance : IsScalarTower K (T.field K m) (T.field K (m * p)) :=
  T.isScalarTower_fieldAlgebra K (dvd_mul_right m p)

private local instance : IsScalarTower K (T.field K (m * p)) (T.field K (m * ℓ * p)) :=
  T.isScalarTower_fieldAlgebra K ⟨ℓ, (Nat.mul_right_comm m p ℓ).symm⟩

private local instance : IsCyclotomicExtension {m * p * ℓ} K (T.field K (m * ℓ * p)) := by
  rw [Nat.mul_right_comm m p ℓ]; infer_instance

private theorem algebraMap_zeta_mul_eq_pow :
    algebraMap (T.field K (m * p)) (T.field K (m * ℓ * p)) (T.zeta K (m * p)) =
      T.zeta K (m * ℓ * p) ^ ℓ := by
  have hdiv : m * ℓ * p / (m * p) = ℓ := by
    rw [Nat.mul_right_comm m ℓ p,
      Nat.mul_div_cancel_left _ (Nat.mul_pos (NeZero.pos m) (NeZero.pos p))]
  rw [T.algebraMap_zeta K ⟨ℓ, (Nat.mul_right_comm m p ℓ).symm⟩, hdiv]

private theorem isPrimitiveRoot_zeta_mul_comm :
    IsPrimitiveRoot (T.zeta K (m * ℓ * p)) (m * p * ℓ) := by
  rw [Nat.mul_right_comm m p ℓ]
  exact T.isPrimitiveRoot_zeta K (m * ℓ * p)

omit [Field Ω] [Algebra K Ω] [NeZero p] [NeZero m] [NeZero ℓ] in
private theorem irreducible_cyclotomic_mul_comm {m ℓ p : ℕ}
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) :
    Irreducible (cyclotomic (m * p * ℓ) K) := by
  rw [Nat.mul_right_comm m p ℓ]
  exact hirr

/-- **Auxiliary-prime norm relation when `ℓ ∣ mp`**: `N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) = c_m`,
provided `Φ_{mℓp}` is irreducible over `K`. This covers both the auxiliary-prime case `ℓ ∣ m` and
the `p`-tower case `ℓ = p`. -/
theorem norm_extendedCyclotomicNumber_mul_of_dvd
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : ℓ ∣ m * p) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.field K m) (T.extendedCyclotomicNumber K p (m * ℓ)) =
      T.extendedCyclotomicNumber K p m := by
  simpa only [extendedCyclotomicNumber_def] using
    (T.isPrimitiveRoot_zeta_mul_comm K m).norm_norm_one_sub_of_dvd
      (M := T.field K (m * p)) (N := T.field K (m * ℓ * p))
      (K := T.field K m) (L := T.field K (m * ℓ))
      (irreducible_cyclotomic_mul_comm K hirr) (T.algebraMap_zeta_mul_eq_pow K m) h

/-- **Auxiliary-prime norm relation for `c` when `ℓ` is prime to `mp`**:
`N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) * σ_ℓ⁻¹(c_m) = c_m` provided `Φ_{mℓp}` is irreducible over `K`
(which also implies `Φ_m` is irreducible over `K`), where `σ_ℓ⁻¹` is the inverse of the
exponent-`ℓ` automorphism `ζ_m ↦ ζ_m ^ ℓ` on `K(ζ_m)` (the inverse arithmetic Frobenius over `ℚ`,
or at a prime of `K` with residue cardinality `ℓ`). Holds at `m = 1` as well. -/
theorem norm_extendedCyclotomicNumber_mul_autEquivPow_symm_inv_apply [Fact ℓ.Prime]
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (hcop : ℓ.Coprime (m * p)) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    haveI := IsCyclotomicExtension.neZero' (m * ℓ * p) K (T.field K (m * ℓ * p))
    Algebra.norm (T.field K m) (T.extendedCyclotomicNumber K p (m * ℓ)) *
        (IsCyclotomicExtension.autEquivPow (T.field K m)
          (TauCeti.irreducible_cyclotomic_of_dvd hirr
            (dvd_mul_of_dvd_left (dvd_mul_right m ℓ) p))).symm
          (ZMod.unitOfCoprime ℓ (hcop.coprime_dvd_right (dvd_mul_right m p)))⁻¹
          (T.extendedCyclotomicNumber K p m) =
      T.extendedCyclotomicNumber K p m := by
  have := IsCyclotomicExtension.neZero' (m * ℓ * p) K (T.field K (m * ℓ * p))
  simpa only [extendedCyclotomicNumber_def] using
    (T.isPrimitiveRoot_zeta_mul_comm K m).norm_norm_one_sub_mul_autEquivPow_symm_inv_apply
      (M := T.field K (m * p)) (N := T.field K (m * ℓ * p))
      (K := T.field K m) (L := T.field K (m * ℓ))
      (irreducible_cyclotomic_mul_comm K hirr) (T.algebraMap_zeta_mul_eq_pow K m)
      (TauCeti.irreducible_cyclotomic_of_dvd hirr (dvd_mul_of_dvd_left (dvd_mul_right m ℓ) p))
      (dvd_mul_right m p) hcop

/-- **Auxiliary-prime norm relation for `c` as a quotient**: for `mp > 1` and a prime `ℓ`
coprime to `mp`, `N_{K(ζ_{mℓ})/K(ζ_m)}(c_{mℓ}) = c_m / σ_ℓ⁻¹(c_m)` provided `Φ_{mℓp}` is
irreducible over `K` (which also implies `Φ_m` is irreducible over `K`), where `σ_ℓ⁻¹` is the
inverse of the exponent-`ℓ` automorphism `ζ_m ↦ ζ_m ^ ℓ` on `K(ζ_m)` (the inverse arithmetic
Frobenius over `ℚ`, or at a prime of `K` with residue cardinality `ℓ`). -/
theorem norm_extendedCyclotomicNumber_mul_eq_div_autEquivPow_symm_inv_apply [Fact ℓ.Prime]
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (hcop : ℓ.Coprime (m * p))
    (hmp : 1 < m * p) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    haveI := IsCyclotomicExtension.neZero' (m * ℓ * p) K (T.field K (m * ℓ * p))
    Algebra.norm (T.field K m) (T.extendedCyclotomicNumber K p (m * ℓ)) =
      T.extendedCyclotomicNumber K p m /
        (IsCyclotomicExtension.autEquivPow (T.field K m)
          (TauCeti.irreducible_cyclotomic_of_dvd hirr
            (dvd_mul_of_dvd_left (dvd_mul_right m ℓ) p))).symm
          (ZMod.unitOfCoprime ℓ (hcop.coprime_dvd_right (dvd_mul_right m p)))⁻¹
          (T.extendedCyclotomicNumber K p m) := by
  refine eq_div_of_mul_eq ?_
    (T.norm_extendedCyclotomicNumber_mul_autEquivPow_symm_inv_apply K m hirr hcop)
  exact (_root_.map_ne_zero _).2 (T.extendedCyclotomicNumber_ne_zero K p m hmp.ne')

end NormRelations

/-- **Tower norm relation for `c`**: `N_{K(ζ_{mp})/K(ζ_m)}(c_{mp}) = c_m` for every `m ≥ 1`,
provided `Φ_{mp^2}` is irreducible over `K`. -/
theorem norm_extendedCyclotomicNumber_mul (hirr : Irreducible (cyclotomic (m * p * p) K)) :
    letI := T.fieldAlgebra K (dvd_mul_right m p)
    Algebra.norm (T.field K m) (T.extendedCyclotomicNumber K p (m * p)) =
      T.extendedCyclotomicNumber K p m :=
  T.norm_extendedCyclotomicNumber_mul_of_dvd K m hirr (dvd_mul_left p m)

end TauCeti.CompatibleCyclotomicTower

/-! For `p = 3`, `c_1 = 3`; for `p = 5`, `c_5 = 1 - ζ_5`, `c_3 = -ζ_3` (a root of unity), and
`c_2 = 1` with `N(c_2) = 1 = c_1 / σ_2⁻¹(c_1)`.
For `p = 2, ℓ = 3`, `N(c_3) = 1 = c_1 / σ_3⁻¹(c_1)`. -/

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

example : T.extendedCyclotomicNumber ℚ 5 2 = 1 :=
  T.extendedCyclotomicNumber_two ℚ ⟨5, Nat.prime_five, by decide, dvd_rfl⟩
    (cyclotomic.irreducible_rat (by norm_num))

example :
    letI := T.fieldAlgebra ℚ (dvd_mul_right 1 2)
    Algebra.norm (T.field ℚ 1) (T.extendedCyclotomicNumber ℚ 5 (1 * 2)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let _ := T.fieldAlgebra ℚ (dvd_mul_right 1 2)
  have h := T.norm_extendedCyclotomicNumber_mul_eq_div_autEquivPow_symm_inv_apply ℚ (p := 5) 1
    (ℓ := 2) (cyclotomic.irreducible_rat (by norm_num)) (by decide) (by norm_num)
  rw [T.extendedCyclotomicNumber_one ℚ (cyclotomic.irreducible_rat (by norm_num)),
    map_natCast, div_self (by norm_num)] at h
  exact h

example :
    letI := T.fieldAlgebra ℚ (dvd_mul_right 1 3)
    Algebra.norm (T.field ℚ 1) (T.extendedCyclotomicNumber ℚ 2 (1 * 3)) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := T.fieldAlgebra ℚ (dvd_mul_right 1 3)
  have h := T.norm_extendedCyclotomicNumber_mul_eq_div_autEquivPow_symm_inv_apply ℚ (p := 2) 1
    (ℓ := 3) (cyclotomic.irreducible_rat (by norm_num)) (by decide) (by norm_num)
  rw [T.extendedCyclotomicNumber_one ℚ (cyclotomic.irreducible_rat (by norm_num)),
    map_natCast, div_self (by norm_num)] at h
  exact h

end Examples
