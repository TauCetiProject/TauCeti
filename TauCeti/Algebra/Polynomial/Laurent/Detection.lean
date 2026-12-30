/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent.Roots
public import Mathlib.GroupTheory.Exponent
public import Mathlib.RingTheory.Algebraic.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import TauCeti.Algebra.Polynomial.Laurent.FractionRing
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Detecting Laurent polynomials by evaluations

An infinite family of distinct units in an integral domain detects Laurent polynomials over a
commutative semiring, provided that the coefficient homomorphism is injective. This applies in
particular to reconstructing a polynomial from specializations of an invertible variable to
successive powers of an indeterminate. Evaluation at a single transcendental unit also detects
Laurent polynomials over a commutative ring. In a domain with infinitely many units the
power functions on units distinguish integer exponents (`Units.val_zpow_injective_of_infinite`).
Hence the unit group of a domain has exponent zero exactly when it is infinite
(`Units.exponent_eq_zero_iff_infinite`).

As a consequence, an endomorphism of a field that fixes infinitely many elements and agrees with a
Laurent polynomial at every unit is the identity (`RingHom.eq_id_of_forall_eval₂_eq`). For
instance complex conjugation is not a Laurent polynomial function on `ℂˣ`.

Evaluation at the generic point of the fraction field of `ℤ[v, v⁻¹]` is injective, so an
identity in `ℤ[v, v⁻¹]` holds as soon as it holds at every unit `q` with `q - q⁻¹ ≠ 0` of every
field (`TauCeti.eq_of_forall_laurentEval_eq`). This transports identities of field-valued
quantum numbers to their Laurent forms.

For a finite sum of monomials `∑ i ∈ s, cᵢ tᵏⁱ` over a field, in which several indices may share
an exponent, detection says: if the sum takes a constant value `d` at infinitely many `t`, then
the coefficients with any given exponent `m` sum to `d` when `m = 0` and to `0` otherwise
(`TauCeti.sum_filter_eq_ite_of_forall_sum_mul_zpow_eq`).
-/

public section

namespace LaurentPolynomial

open scoped Polynomial

variable {R S : Type*} [CommSemiring R] [CommRing S]

end LaurentPolynomial

namespace RingHom

open LaurentPolynomial

variable {R S : Type*} [CommSemiring R] [CommRing S] [IsDomain S]

/-- Evaluations along any infinite range of units in an integral domain jointly detect
Laurent polynomials over a commutative semiring, provided the coefficient homomorphism
is injective. The index type need not be countable, and the family need not be injective. -/
theorem laurent_eval₂_family_injective {ι : Type*} (f : R →+* S)
    (hf : Function.Injective f) (u : ι → Sˣ) (hu : Set.Infinite (Set.range u)) :
    Function.Injective (fun p : LaurentPolynomial R ↦ fun i ↦ eval₂ f (u i) p) := by
  let _ := f.toAlgebra
  let _ : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr <| by
    simpa only [RingHom.algebraMap_toAlgebra] using hf
  intro p q hpq
  apply LaurentPolynomial.eq_of_infinite_smeval_eq (S := S)
  refine hu.mono ?_
  rintro x ⟨i, rfl⟩
  rw [Set.mem_ofPred_eq]
  simpa only [← LaurentPolynomial.eval₂_eq_smeval,
    RingHom.algebraMap_toAlgebra] using congrFun hpq i

/-- **A field endomorphism that is a Laurent polynomial on units is the identity**, provided it
fixes infinitely many elements: if `σ u = p(u)` for every unit `u` of `K`, then `σ = id`. -/
theorem eq_id_of_forall_eval₂_eq {K : Type*} [Field K] (σ : K →+* K)
    (hσ : {x : K | σ x = x}.Infinite) (p : LaurentPolynomial K)
    (h : ∀ u : Kˣ, eval₂ (RingHom.id K) u p = σ u) : σ = RingHom.id K := by
  have hfix : {u : Kˣ | σ u = u}.Infinite := by
    refine Set.Infinite.of_image Units.val ((hσ.sdiff (Set.finite_singleton 0)).mono ?_)
    rintro x ⟨hx, hx0⟩
    exact ⟨Units.mk0 x hx0, hx, rfl⟩
  -- `p` agrees with `T` at the infinitely many nonzero fixed points of `σ`, so `p = T`.
  have hp : p = T 1 := by
    refine LaurentPolynomial.eq_of_infinite_smeval_eq (S := K) (hfix.mono ?_)
    intro u hu
    rw [Set.mem_ofPred_eq, ← eval₂_eq_smeval, ← eval₂_eq_smeval]
    simp [h, hu.out]
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simpa [hp] using (h (Units.mk0 x hx)).symm

end RingHom

namespace Units

open LaurentPolynomial
open scoped Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Two integer exponents that give the same power function on the units of a domain with
infinitely many units must be equal. -/
theorem val_zpow_injective_of_infinite (R : Type*) [CommRing R] [IsDomain R] [Infinite Rˣ] :
    Function.Injective (fun n : ℤ ↦ fun t : Rˣ ↦ ((t ^ n : Rˣ) : R)) := by
  intro m n h
  have he : (LaurentPolynomial.T m : LaurentPolynomial R) = LaurentPolynomial.T n := by
    apply RingHom.laurent_eval₂_family_injective (RingHom.id R) Function.injective_id id
      (Set.infinite_range_of_injective Function.injective_id)
    simpa only [LaurentPolynomial.eval₂_T, id_eq] using h
  exact AddMonoidAlgebra.single_left_injective one_ne_zero he

/-- The unit group of a domain has exponent zero exactly when it is infinite. -/
theorem exponent_eq_zero_iff_infinite (R : Type*) [CommRing R] [IsDomain R] :
    Monoid.exponent Rˣ = 0 ↔ Infinite Rˣ := by
  refine ⟨fun h ↦ not_finite_iff_infinite.mp fun _ ↦ Monoid.exponent_ne_zero_of_finite h,
    fun _ ↦ ?_⟩
  refine Nat.cast_eq_zero.mp (val_zpow_injective_of_infinite R (funext fun u ↦ ?_))
  simp [Monoid.pow_exponent_eq_one]

/-- Evaluation at a transcendental unit is injective. -/
theorem laurent_eval₂_injective_of_transcendental (u : Sˣ)
    (hu : Transcendental R (u : S)) :
    Function.Injective (eval₂ (algebraMap R S) u) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (Polynomial.X : R[X]))]
  intro p q
  simp only [algebraMap_eq_toLaurent, Polynomial.toLaurent_inj, eval₂_toLaurent,
    ← Polynomial.aeval_def]
  exact (transcendental_iff_injective.mp hu).eq_iff.symm

end Units

namespace TauCeti

open LaurentPolynomial

/-- **Identities of integral Laurent polynomials can be checked at generic parameters**: two
elements of `ℤ[v, v⁻¹]` are equal as soon as their values agree at every unit `q` with
`q - q⁻¹ ≠ 0` of every field. Indeed evaluation at the generic point `v` of the fraction field
`ℚ(v)` of `ℤ[v, v⁻¹]` is injective, and `v - v⁻¹ ≠ 0` there. This transports identities between
the field quantum integers to their Laurent forms. -/
theorem eq_of_forall_laurentEval_eq {p p' : ℤ[T;T⁻¹]}
    (h : ∀ (K : Type) [Field K] (u : Kˣ), (u : K) - (u : K)⁻¹ ≠ 0 →
      laurentEval u p = laurentEval u p') :
    p = p' := by
  obtain ⟨K, _, f, hf, v, hv⟩ : ∃ (K : Type) (_ : Field K) (f : ℤ[T;T⁻¹] →+* K),
      Function.Injective f ∧ ∃ v : Kˣ, f (genericUnit ℤ) = v :=
    ⟨FractionRing ℤ[T;T⁻¹], inferInstance, algebraMap _ _, IsFractionRing.injective _ _,
      fractionGenericUnit, val_fractionGenericUnit.symm⟩
  have hinj : Function.Injective (laurentEval (R := ℤ) v) := by
    rwa [← laurentEval_unique v { f with commutes' := fun c => by simp }
      (by simpa only [AlgHom.coe_mk, genericUnit_val] using hv)]
  refine hinj (h K v ?_)
  -- `v - v⁻¹` is the image of `T - T⁻¹`, which is nonzero.
  have hT := T_sub_T_ne_zero (R := ℤ) (by decide : (1 : ℤ) ≠ -1)
  simpa [Units.val_inv_eq_inv_val] using hinj.ne hT

/-- **Monomial sums that are constant on an infinite set.** If `∑ i ∈ s, cᵢ tᵏⁱ = d` for
infinitely many `t` in a field, then for every exponent `m` the coefficients `cᵢ` with `kᵢ = m`
sum to `d` when `m = 0` and to `0` otherwise. Several indices may share an exponent, and `0`
may belong to the set, where `0 ^ k` takes its junk values. -/
theorem sum_filter_eq_ite_of_forall_sum_mul_zpow_eq {K ι : Type*} [Field K] {s : Finset ι}
    {c : ι → K} {k : ι → ℤ} {d : K} {S : Set K} (hS : S.Infinite)
    (h : ∀ t ∈ S, ∑ i ∈ s, c i * t ^ k i = d) (m : ℤ) :
    ∑ i ∈ s with k i = m, c i = if m = 0 then d else 0 := by
  classical
  -- The Laurent polynomial `∑ cᵢ Tᵏⁱ - d` vanishes at the infinitely many nonzero points of `S`.
  let p : K[T;T⁻¹] := ∑ i ∈ s, C (c i) * T (k i) - C d
  have hp : p = 0 := by
    refine eq_zero_of_infinite_smeval_eq_zero (S := K) p ?_
    refine Set.Infinite.of_image Units.val ((hS.sdiff (Set.finite_singleton 0)).mono ?_)
    rintro t ⟨ht, ht0 : t ≠ 0⟩
    refine ⟨Units.mk0 t ht0, ?_, rfl⟩
    simpa [← eval₂_eq_smeval, p, sub_eq_zero] using h t ht
  simpa [p, coeff_C_mul, Finset.sum_filter, sub_eq_zero, eq_comm (b := m)] using
    congr(($hp).coeff m)

end TauCeti
