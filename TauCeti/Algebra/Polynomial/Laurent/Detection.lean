/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent.Roots
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.TensorProduct.Free

/-!
# Detecting Laurent polynomials by evaluations

An infinite family of distinct units in a commutative ring with no zero divisors detects Laurent
polynomials over a commutative semiring, provided that the coefficient homomorphism is injective
(`RingHom.laurent_eval₂_family_injective`). This applies in particular to reconstructing a
polynomial from specializations of an invertible variable to successive powers of an indeterminate.
Evaluation at a single unit `u` of an `R`-algebra (not necessarily commutative) is injective if and
only if `u` is transcendental over `R` (`Units.laurentEval_injective_iff_transcendental` and
`Units.laurent_eval₂_injective_iff_transcendental`).

In a commutative ring with no zero divisors and infinitely many units, the power functions on units
distinguish integer exponents (`Units.val_zpow_injective_of_infinite`). Hence the unit group of a
commutative ring with no zero divisors has exponent zero exactly when it is infinite
(`Units.exponent_eq_zero_iff_infinite`).

As a consequence, an endomorphism of a field that fixes infinitely many elements and agrees with a
Laurent polynomial at every unit is the identity (`RingHom.eq_id_of_forall_eval₂_eq`). For
instance complex conjugation is not a Laurent polynomial function on `ℂˣ`.

Evaluation at the generic point of the fraction field of `R[T;T⁻¹]` is injective over any
commutative ring `R` without zero divisors, so an identity in `R[T;T⁻¹]` holds as soon as it holds
at every transcendental unit of every field over `R` (`TauCeti.eq_of_forall_laurentEval_eq`, and
`TauCeti.eq_of_forall_laurentEval_int_eq` for `R = ℤ`). This transports identities of field-valued
specializations to their Laurent forms.

For a finite sum of monomials `∑ i ∈ s, cᵢ tᵏⁱ` over a field, in which several indices may share
an exponent, detection says: if the sum takes a constant value `d` at infinitely many `t`, then
the coefficients with any given exponent `m` sum to `d` when `m = 0` and to `0` otherwise
(`TauCeti.sum_filter_eq_ite_of_forall_sum_mul_zpow_eq`).

Over a domain, evaluations at an infinite family of units also detect Laurent polynomials with
coefficients in a free module (`TauCeti.eq_of_forall_rTensor_laurentEval_apply_eq`). If there are
infinitely many units, all units form such a family
(`TauCeti.eq_of_forall_rTensor_laurentEval_eq`).
-/

public section

namespace RingHom

open LaurentPolynomial

/-- Evaluations along any infinite range of units in a commutative ring with no zero divisors
jointly detect Laurent polynomials over a commutative semiring, provided the coefficient
homomorphism is injective. The index type need not be countable, and the family need not be
injective. -/
theorem laurent_eval₂_family_injective {R S ι : Type*} [CommSemiring R] [CommRing S]
    [NoZeroDivisors S] (f : R →+* S) (hf : Function.Injective f) (u : ι → Sˣ)
    (hu : Set.Infinite (Set.range u)) :
    Function.Injective (fun p : LaurentPolynomial R ↦ fun i ↦ eval₂ f (u i) p) := by
  have : Nontrivial S := by
    obtain ⟨a, _, b, _, hab⟩ := hu.nontrivial
    exact ⟨a, b, Units.val_injective.ne hab⟩
  have : IsDomain S := NoZeroDivisors.to_isDomain S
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

/-- Evaluation of Laurent polynomials at a unit `u` is injective if and only if `u` is
transcendental over the coefficient ring. The target algebra need not be commutative. -/
theorem laurentEval_injective_iff_transcendental {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (u : Aˣ) :
    Function.Injective (TauCeti.laurentEval (R := R) u) ↔ Transcendental R (u : A) := by
  rw [transcendental_iff_injective]
  refine ⟨fun h p q hpq ↦ Polynomial.toLaurent_injective <|
      h (by simpa only [TauCeti.laurentEval_toLaurent] using hpq),
    fun h p q hpq ↦ ?_⟩
  obtain ⟨n, r, hr⟩ := exists_T_pow (p - q)
  have hr0 : Polynomial.aeval (u : A) r = 0 := by
    rw [← TauCeti.laurentEval_toLaurent, hr, map_mul, map_sub, hpq, sub_self, zero_mul]
  have h0 : r = 0 := h (hr0.trans (map_zero _).symm)
  rw [h0, map_zero] at hr
  exact sub_eq_zero.mp ((isUnit_T (n : ℤ)).mul_left_eq_zero.mp hr.symm)

/-- Evaluation of Laurent polynomials via `LaurentPolynomial.eval₂` at a unit `u` is injective if
and only if `u` is transcendental over the coefficient ring. -/
theorem laurent_eval₂_injective_iff_transcendental {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (u : Sˣ) :
    Function.Injective (eval₂ (algebraMap R S) u) ↔ Transcendental R (u : S) := by
  have h : (eval₂ (algebraMap R S) u : R[T;T⁻¹] → S) = TauCeti.laurentEval (R := R) u :=
    funext fun p ↦ (TauCeti.laurentEval_eq_eval₂ u p).symm
  rw [h, laurentEval_injective_iff_transcendental]

/-- Two integer exponents that give the same power function on the units of a commutative
ring with no zero divisors and infinitely many units must be equal. -/
theorem val_zpow_injective_of_infinite (R : Type*) [CommRing R] [NoZeroDivisors R] [Infinite Rˣ] :
    Function.Injective (fun n : ℤ ↦ fun t : Rˣ ↦ ((t ^ n : Rˣ) : R)) := by
  have : Nontrivial R := Units.val_injective.nontrivial
  intro m n h
  have he : (LaurentPolynomial.T m : LaurentPolynomial R) = LaurentPolynomial.T n := by
    apply RingHom.laurent_eval₂_family_injective (RingHom.id R) Function.injective_id id
      (Set.infinite_range_of_injective Function.injective_id)
    simpa only [LaurentPolynomial.eval₂_T, id_eq] using h
  exact AddMonoidAlgebra.single_left_injective one_ne_zero he

/-- The unit group of a commutative ring with no zero divisors has exponent zero exactly when it is
infinite. -/
theorem exponent_eq_zero_iff_infinite (R : Type*) [CommRing R] [NoZeroDivisors R] :
    Monoid.exponent Rˣ = 0 ↔ Infinite Rˣ := by
  refine ⟨fun h ↦ not_finite_iff_infinite.mp fun _ ↦ Monoid.exponent_ne_zero_of_finite h,
    fun _ ↦ ?_⟩
  refine Nat.cast_eq_zero.mp (val_zpow_injective_of_infinite R (funext fun u ↦ ?_))
  simp [Monoid.pow_exponent_eq_one]

end Units

namespace TauCeti

open LaurentPolynomial

universe u

/-- **Identities of Laurent polynomials can be checked at transcendental units of fields**: two
elements of `R[T;T⁻¹]` over a commutative ring without zero divisors are equal as soon as their
evaluations agree at every unit `u` of every field `K` over `R` that is transcendental over `R`. -/
theorem eq_of_forall_laurentEval_eq {R : Type u} [CommRing R] [NoZeroDivisors R]
    {p p' : R[T;T⁻¹]}
    (h : ∀ (K : Type u) [Field K] [Algebra R K] (u : Kˣ), Transcendental R (u : K) →
      laurentEval u p = laurentEval u p') :
    p = p' := by
  nontriviality R
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let K := FractionRing R[T;T⁻¹]
  let f : R[T;T⁻¹] →ₐ[R] K := IsScalarTower.toAlgHom R R[T;T⁻¹] K
  let v : Kˣ := Units.map (f : R[T;T⁻¹] →* K) (genericUnit R)
  have hf : f = laurentEval v := laurentEval_unique v f (by simp [v])
  have hinj : Function.Injective (laurentEval (R := R) v) := by
    rw [← hf]
    exact IsFractionRing.injective R[T;T⁻¹] K
  exact hinj (h K v ((Units.laurentEval_injective_iff_transcendental (R := R) v).mp hinj))

/-- **Identities of integral Laurent polynomials can be checked at transcendental units of fields**:
specialization of `TauCeti.eq_of_forall_laurentEval_eq` to `ℤ[T;T⁻¹]` using the canonical
`ℤ`-algebra structure on each field `K`. -/
theorem eq_of_forall_laurentEval_int_eq {p p' : ℤ[T;T⁻¹]}
    (h : ∀ (K : Type) [Field K] (u : Kˣ), Transcendental ℤ (u : K) →
      laurentEval u p = laurentEval u p') :
    p = p' :=
  eq_of_forall_laurentEval_eq fun K _ inst u hu ↦ by
    obtain rfl := Subsingleton.elim inst (Ring.toIntAlgebra K)
    exact h K u hu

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

open TensorProduct in
/-- **Evaluations at an infinite family of units detect Laurent polynomials with coefficients in a
free module**: over a domain `R`, an element of `R[T;T⁻¹] ⊗[R] M` is determined by its values in
`R ⊗[R] M` at a family of units of `R` with infinite range. The index type need not be countable,
and the family need not be injective. -/
theorem eq_of_forall_rTensor_laurentEval_apply_eq {R M ι : Type*} [CommRing R] [NoZeroDivisors R]
    [AddCommMonoid M] [Module R M] [Module.Free R M] (u : ι → Rˣ) (hu : Set.Infinite (Set.range u))
    {s t : LaurentPolynomial R ⊗[R] M}
    (h : ∀ i, (laurentEval (R := R) (u i)).toLinearMap.rTensor M s =
      (laurentEval (R := R) (u i)).toLinearMap.rTensor M t) : s = t := by
  let b := Module.Free.chooseBasis R M
  refine (Algebra.TensorProduct.basis (LaurentPolynomial R) b).ext_elem fun j ↦ ?_
  refine RingHom.laurent_eval₂_family_injective (RingHom.id R) Function.injective_id u hu
    (funext fun i ↦ ?_)
  have hi := congrArg (fun x ↦ (Algebra.TensorProduct.basis R b).repr x j) (h i)
  simpa only [Algebra.TensorProduct.basis_repr_rTensor, laurentEval_eq_eval₂,
    Algebra.algebraMap_self] using hi

open TensorProduct in
/-- **Evaluations at units detect Laurent polynomials with coefficients in a free module**: over a
domain `R` with infinitely many units, an element of `R[T;T⁻¹] ⊗[R] M` is determined by its values
in `R ⊗[R] M` at the units of `R`. -/
theorem eq_of_forall_rTensor_laurentEval_eq {R M : Type*} [CommRing R] [NoZeroDivisors R]
    [Infinite Rˣ] [AddCommMonoid M] [Module R M] [Module.Free R M]
    {s t : LaurentPolynomial R ⊗[R] M}
    (h : ∀ z : Rˣ, (laurentEval (R := R) z).toLinearMap.rTensor M s =
      (laurentEval (R := R) z).toLinearMap.rTensor M t) : s = t :=
  eq_of_forall_rTensor_laurentEval_apply_eq id
    (Set.infinite_range_of_injective Function.injective_id) h

end TauCeti
