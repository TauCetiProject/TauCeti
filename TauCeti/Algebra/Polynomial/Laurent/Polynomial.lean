/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Quotient.Defs

import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Laurent polynomials coming from polynomials

A Laurent polynomial comes from a polynomial exactly when all its negative coefficients
vanish. The same criterion applies to an algebra homomorphism with Laurent-polynomial values:
it factors through `Polynomial.toLaurent` exactly when all negative coefficients of its values
vanish, and such a factorization is unique because `Polynomial.toLaurent` is injective.

Multiplying by `T⁻¹` moves a polynomial `p` out of the image only by its constant coefficient:
`p T⁻¹ = divX p + p(0) T⁻¹`. Correspondingly, `T f` is a polynomial exactly when `f` is a
polynomial plus the multiple `f₋₁ T⁻¹` of `T⁻¹` by its coefficient of degree `-1`, and no nonzero
multiple of a negative power of `T` is a polynomial. In the `R[X]`-module `R[T;T⁻¹] ⧸ R[X]` of
principal parts, these say that multiplication by `X` is onto, with kernel spanned by the class
of `T⁻¹`.

## Main results

* `TauCeti.exists_toLaurent_eq_iff`: a Laurent polynomial lies in the image of
  `Polynomial.toLaurent` iff its negative coefficients vanish.
* `TauCeti.exists_algHom_toLaurent_comp_eq_iff`: the same criterion for a Laurent-valued
  algebra homomorphism to factor through `Polynomial.toLaurentAlg`.
* `LaurentPolynomial.isScalarTower_polynomial`: the scalar tower `R → R[X] → R[T;T⁻¹]` along
  `Polynomial.toLaurent`.
* `LaurentPolynomial.faithfulSMul_polynomial`: polynomials act faithfully on Laurent
  polynomials.
* `LaurentPolynomial.smul_eq_toLaurent_mul`: polynomials act on Laurent polynomials by
  multiplication.
* `LaurentPolynomial.invert_toLaurent_expand`: inverting the variable in `p(T ^ k)` gives
  `T ^ (-k N)` times the reflection of `p` at `T ^ k`.
* `LaurentPolynomial.toLaurent_reflect`: the reflection of `p` at a bound `N` on its degree is
  `T ^ N p(T⁻¹)`.
* `Polynomial.toLaurent_expand_X_pow_mul`: under `X ↦ T ^ k`, multiplication by `X ^ n`
  becomes multiplication by `T (k n)`.
* `LaurentPolynomial.toLaurent_eq_invert_toLaurent_iff`: `P(T) = Q(T⁻¹)` iff `P` and `Q` are the
  same constant polynomial.
* `LaurentPolynomial.bijective_toLaurent_add_invert_X_mul`: every Laurent polynomial decomposes
  uniquely as `P(T) + T⁻¹ Q(T⁻¹)` with `P, Q : R[X]`.
* `LaurentPolynomial.toLaurent_comp_mapRingHom`: the inclusion of polynomials commutes with maps
  of coefficient rings.
* `Polynomial.toLaurent_mul_T_neg_one`: `p T⁻¹ = divX p + p(0) T⁻¹`.
* `LaurentPolynomial.C_mul_T_eq_toLaurent_iff`: `a Tⁿ` with `n < 0` is a polynomial only when
  `a = 0`.
* `LaurentPolynomial.T_notMem_range_toLaurent`: `Tⁿ` with `n < 0` is not a polynomial.
* `LaurentPolynomial.T_one_mul_mem_range_toLaurent_iff`: `T f` is a polynomial exactly when
  `f - f₋₁ T⁻¹` is.
* `LaurentPolynomial.nontrivial_quotient_range_algebraLinearMap`: the quotient of the Laurent
  polynomials by the polynomials is nontrivial.
* `LaurentPolynomial.X_smul_eq_zero_iff_exists_eq_C_smul_mk_T_neg_one`: in this quotient, the
  kernel of multiplication by `X` is spanned by the class of `T⁻¹`.
-/

public section

namespace TauCeti

variable {R A H : Type*}

/-- A Laurent polynomial comes from a polynomial exactly when its negative coefficients vanish. -/
@[simp]
theorem exists_toLaurent_eq_iff [Semiring A] {p : LaurentPolynomial A} :
    (∃ q : Polynomial A, q.toLaurent = p) ↔ ∀ n : ℤ, n < 0 → p.coeff n = 0 := by
  have hrange : p ∈ Set.range Polynomial.toLaurent ↔
      p.coeff ∈ Set.range (Finsupp.mapDomain (Nat.cast : ℕ → ℤ)) :=
    ⟨fun ⟨q, hq⟩ ↦ ⟨q.coeff, congrArg AddMonoidAlgebra.coeff hq⟩,
      fun ⟨q, hq⟩ ↦ ⟨.ofCoeff q, AddMonoidAlgebra.coeff_injective hq⟩⟩
  rw [← Set.mem_range, hrange, Finsupp.mem_range_mapDomain_iff _ Nat.cast_injective]
  refine forall_congr' fun n ↦ imp_congr_left ?_
  rw [not_iff_comm, not_lt]
  exact ⟨fun hn ↦ ⟨n.toNat, by omega⟩, by rintro ⟨m, rfl⟩; omega⟩

variable [CommSemiring R] [CommSemiring A] [Semiring H]
variable [Algebra R A] [Algebra R H]

/-- A Laurent-valued algebra homomorphism extends to polynomial values exactly when all its
negative coefficients vanish. -/
theorem exists_algHom_toLaurent_comp_eq_iff {f : H →ₐ[R] LaurentPolynomial A} :
    (∃ F : H →ₐ[R] Polynomial A,
      (Polynomial.toLaurentAlg.restrictScalars R).comp F = f) ↔
      ∀ h : H, ∀ n : ℤ, n < 0 → (f h).coeff n = 0 := by
  constructor
  · rintro ⟨F, rfl⟩ h
    exact exists_toLaurent_eq_iff.mp ⟨F h, rfl⟩
  · intro hf
    let i : Polynomial A →ₐ[R] LaurentPolynomial A :=
      Polynomial.toLaurentAlg.restrictScalars R
    let e := AlgEquiv.ofInjective i Polynomial.toLaurent_injective
    let F := e.symm.toAlgHom.comp (f.codRestrict i.range fun h ↦
      exists_toLaurent_eq_iff.mpr (hf h))
    exact ⟨F, AlgHom.ext fun h ↦ congrArg Subtype.val (e.apply_symm_apply _)⟩

end TauCeti

namespace LaurentPolynomial

open Polynomial

/-- The scalar tower `R → R[X] → R[T;T⁻¹]`, along `Polynomial.toLaurent`. -/
instance isScalarTower_polynomial (R : Type*) [CommSemiring R] :
    IsScalarTower R R[X] R[T;T⁻¹] :=
  .of_algebraMap_eq fun r ↦ by simp [← C_eq_algebraMap]

/-- Polynomials act faithfully on Laurent polynomials: `Polynomial.toLaurent` is injective. -/
instance faithfulSMul_polynomial (R : Type*) [CommSemiring R] : FaithfulSMul R[X] R[T;T⁻¹] :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ h ↦
    toLaurent_injective (by simpa [algebraMap_eq_toLaurent] using h)

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The linear map `Algebra.linearMap R[X] R[T;T⁻¹]` is `Polynomial.toLaurent`, as functions. -/
theorem coe_algebraLinearMap_eq_toLaurent :
    ⇑(Algebra.linearMap R[X] R[T;T⁻¹]) = toLaurent :=
  funext algebraMap_eq_toLaurent

/-- The additive map underlying `Algebra.linearMap R[X] R[T;T⁻¹]` is that of
`Polynomial.toLaurent`. -/
theorem algebraLinearMap_toAddMonoidHom :
    (Algebra.linearMap R[X] R[T;T⁻¹]).toAddMonoidHom =
      (toLaurent : R[X] →+* R[T;T⁻¹]).toAddMonoidHom :=
  AddMonoidHom.ext algebraMap_eq_toLaurent

/-- Inverting the variable in `p(T ^ k)` gives the reflection `T ^ N p(T ^ (-1))` at `T ^ k`,
times `T ^ (-k N)`, for `N` at least the degree of `p`. This is the substitution form of
`LaurentPolynomial.toLaurent_reverse`. -/
theorem invert_toLaurent_expand {p : R[X]} {N : ℕ} (hp : p.natDegree ≤ N) (k : ℕ) :
    invert (toLaurent (expand R k p)) = toLaurent (expand R k (reflect N p)) * T (-k) ^ N := by
  -- Both sides are evaluations of polynomials, at `T k` and at `T (-k)`.
  have h₁ (q : R[X]) : toLaurent (expand R k q) = q.eval₂ (algebraMap R R[T;T⁻¹]) (T k) := by
    simpa using eval_unique ((toLaurentAlg (R := R)).comp (expand R k)) q
  have h₂ : invert (toLaurent (expand R k p)) = p.eval₂ (algebraMap R R[T;T⁻¹]) (T (-k)) := by
    simpa using eval_unique
      ((invert (R := R)).toAlgHom.comp ((toLaurentAlg (R := R)).comp (expand R k))) p
  rw [h₂, h₁, ← eval₂_reflect_mul_pow _ _ N p hp, invOf_T, neg_neg]

/-- The reflection of `p` at a bound `N` on its degree is `T ^ N p(T⁻¹)`. This is the
fixed-bound form of `LaurentPolynomial.toLaurent_reverse`. -/
theorem toLaurent_reflect {p : R[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    toLaurent (reflect N p) = T N * invert (toLaurent p) := by
  rw [← expand_one p, invert_toLaurent_expand hp 1, expand_one, T_pow, mul_left_comm, ← T_add]
  simp

/-- Under the substitution `X ↦ T ^ k`, multiplication by `X ^ n` becomes multiplication by
`T (k n)`. -/
theorem _root_.Polynomial.toLaurent_expand_X_pow_mul (k n : ℕ) (p : R[X]) :
    toLaurent (expand R k (X ^ n * p)) = T (k * n) * toLaurent (expand R k p) := by
  rw [map_mul, map_mul, map_pow, expand_X, ← pow_mul, toLaurent_X_pow]
  push_cast
  rfl

/-- `P(T) = Q(T⁻¹)` as Laurent polynomials over a commutative semiring `R` if and only if `P` and
`Q` are the same constant polynomial.

Adapted from `New.Variety.eq_C_of_toLaurent_eq` in
`grh/src/Lib/General/Algebra/PerfectAlgebras.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem toLaurent_eq_invert_toLaurent_iff {P Q : R[X]} :
    P.toLaurent = invert Q.toLaurent ↔ ∃ c : R, P = Polynomial.C c ∧ Q = Polynomial.C c := by
  refine ⟨fun hPQ ↦ ?_, ?_⟩
  · have hP : P = Polynomial.C (Q.coeff 0) := by
      rw [Q.as_sum_range] at hPQ
      simpa using congrArg trunc hPQ
    have hQ : Q = Polynomial.C (Q.coeff 0) := by
      rw [← toLaurent_inj, ← invert.injective.eq_iff, ← hPQ, hP]
      simp
    exact ⟨Q.coeff 0, hP, hQ⟩
  · rintro ⟨c, rfl, rfl⟩
    simp

/-- Every Laurent polynomial over a commutative semiring `R` decomposes uniquely as
`P(T) + T⁻¹ Q(T⁻¹)` with `P, Q : R[X]`.

Adapted from `New.Variety.surjective_toLaurent_add_invert` in
`grh/src/Lib/General/Algebra/PerfectAlgebras.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem bijective_toLaurent_add_invert_X_mul :
    Function.Bijective
      (Function.uncurry fun P Q : R[X] ↦ P.toLaurent + invert (X * Q).toLaurent) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨P₁, Q₁⟩ ⟨P₂, Q₂⟩ h
    simp only [Function.uncurry] at h
    have hzero (P : R[X]) : trunc (invert P.toLaurent * T (-1)) = 0 := by
      rw [P.as_sum_range]
      simp only [map_sum, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, toLaurent_C,
        toLaurent_X, invert_C, invert_T, T_pow, mul_assoc, ← T_add, trunc_C_mul_T]
      exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)
    have hinv (f : R[T;T⁻¹]) : invert (invert f) = f := by
      induction f using LaurentPolynomial.induction_on' with
      | add _ _ hu hv => simp [hu, hv]
      | C_mul_T n a => simp
    have hP : P₁ = P₂ := by
      simpa [map_mul, mul_comm (T (-1)), hzero] using congrArg trunc h
    have hQ : Q₁ = Q₂ := by
      have h' := congrArg (fun f ↦ trunc (invert f * T (-1))) h
      simp only [map_add, add_mul, map_mul, hinv, hzero, zero_add, toLaurent_X, invert_T,
        neg_neg, mul_comm (T 1), mul_assoc, ← T_add, neg_add_cancel, T_zero, mul_one,
        trunc_toLaurent] at h'
      exact h'
    exact Prod.ext hP hQ
  · intro f
    induction f using LaurentPolynomial.induction_on' with
    | add u v hu hv =>
      obtain ⟨⟨P₁, Q₁⟩, rfl⟩ := hu
      obtain ⟨⟨P₂, Q₂⟩, rfl⟩ := hv
      exact ⟨(P₁ + P₂, Q₁ + Q₂), by simp [Function.uncurry, mul_add, add_add_add_comm]⟩
    | C_mul_T n a =>
      obtain n | n := n
      · exact ⟨(monomial n a, 0), by simp [Function.uncurry]⟩
      · exact ⟨(0, monomial n a), by simp [Function.uncurry, Int.negSucc_eq]⟩

end CommSemiring

/-- Including polynomials into Laurent polynomials commutes with maps of coefficient rings. -/
theorem toLaurent_comp_mapRingHom {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B) :
    toLaurent.comp (mapRingHom f) = (AddMonoidAlgebra.mapRingHom ℤ f).comp toLaurent := by
  refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_ <;>
    simp only [RingHom.comp_apply, coe_mapRingHom, map_C, map_X, toLaurent_C, toLaurent_X,
      mapRingHom_C, mapRingHom_T]

variable {R : Type*} [Semiring R]

/-- A polynomial acts on Laurent polynomials by multiplication through `Polynomial.toLaurent`. -/
theorem smul_eq_toLaurent_mul (p : R[X]) (f : R[T;T⁻¹]) : p • f = toLaurent p * f :=
  (rfl)

/-- The variable `X` acts on Laurent polynomials as multiplication by `T 1`. -/
theorem X_smul_eq_T_one_mul (f : R[T;T⁻¹]) : (X : R[X]) • f = T 1 * f := by
  rw [smul_eq_toLaurent_mul, toLaurent_X]

/-- Multiplying a polynomial `p` by `T⁻¹` gives the polynomial `divX p` plus the multiple
`p(0) T⁻¹` of `T⁻¹`. -/
theorem _root_.Polynomial.toLaurent_mul_T_neg_one (p : R[X]) :
    toLaurent p * T (-1) = toLaurent p.divX + C (p.coeff 0) * T (-1) := by
  conv_lhs => rw [← X_mul_divX_add p]
  rw [map_add, map_mul, toLaurent_X, toLaurent_C, add_mul, T_mul_mul_T_neg]

/-- A multiple `a Tⁿ` of a negative power of `T` is a polynomial only when it vanishes. -/
theorem C_mul_T_eq_toLaurent_iff {n : ℤ} (hn : n < 0) {a : R} {p : R[X]} :
    C a * T n = toLaurent p ↔ a = 0 ∧ p = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hp⟩ ↦ by simp [ha, hp]⟩
  have ha : a = 0 := by
    have := TauCeti.exists_toLaurent_eq_iff.mp ⟨p, h.symm⟩ n hn
    rwa [coeff_C_mul_T, ite_eq_left rfl] at this
  subst ha
  exact ⟨rfl, by simpa using h.symm⟩

/-- A negative power of `T` is not a polynomial. -/
theorem T_notMem_range_toLaurent [Nontrivial R] {n : ℤ} (hn : n < 0) :
    T n ∉ Set.range (toLaurent : R[X] → R[T;T⁻¹]) := by
  rintro ⟨p, hp⟩
  exact one_ne_zero ((C_mul_T_eq_toLaurent_iff (a := (1 : R)) hn).mp
    (by rw [map_one, one_mul, hp])).1

/-- `T f` is a polynomial exactly when `f` is a polynomial plus the multiple `f₋₁ T⁻¹` of `T⁻¹`
by its coefficient of degree `-1`. -/
theorem T_one_mul_mem_range_toLaurent_iff {f : R[T;T⁻¹]} :
    T 1 * f ∈ Set.range (toLaurent : R[X] → R[T;T⁻¹]) ↔
      ∃ p : R[X], toLaurent p + C (f.coeff (-1)) * T (-1) = f := by
  constructor
  · rintro ⟨q, hq⟩
    have hf : f = toLaurent q.divX + C (q.coeff 0) * T (-1) := by
      rw [← toLaurent_mul_T_neg_one, hq, T_mul_mul_T_neg]
    have hcoeff : f.coeff (-1) = q.coeff 0 := by
      simp [hf, -coeff_toLaurent, coeff_toLaurent_eq_zero_of_neg _ neg_one_lt_zero]
    exact ⟨q.divX, by rw [hcoeff, ← hf]⟩
  · rintro ⟨p, hp⟩
    refine ⟨X * p + Polynomial.C (f.coeff (-1)), ?_⟩
    generalize f.coeff (-1) = a at hp ⊢
    rw [← hp, map_add, map_mul, toLaurent_X, toLaurent_C, mul_add, ← mul_assoc,
      T_mul_mul_T_neg]

/-- The quotient `K[T;T⁻¹] ⧸ K[X]` of the Laurent polynomials by the polynomials is nontrivial, as
the class of `T⁻¹` is nonzero. -/
instance nontrivial_quotient_range_algebraLinearMap {K : Type*} [CommRing K] [Nontrivial K] :
    Nontrivial (K[T;T⁻¹] ⧸ LinearMap.range (Algebra.linearMap K[X] K[T;T⁻¹])) := by
  refine ⟨⟨Submodule.Quotient.mk (T (-1)), 0, fun h0 => ?_⟩⟩
  obtain ⟨p, hp⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
  exact T_notMem_range_toLaurent (n := -1) neg_one_lt_zero
    ⟨p, by simpa [algebraMap_eq_toLaurent] using hp⟩

/-- **The kernel of `X` on the principal parts `K[T;T⁻¹] ⧸ K[X]` is spanned by the class of
`T⁻¹`**: a class killed by `X` is the class of `a T⁻¹` for some `a : K`. If `T f` is a polynomial
then `f` is a polynomial plus `f₋₁ T⁻¹`. -/
theorem X_smul_eq_zero_iff_exists_eq_C_smul_mk_T_neg_one {K : Type*} [CommRing K]
    {t : K[T;T⁻¹] ⧸ LinearMap.range (Algebra.linearMap K[X] K[T;T⁻¹])} :
    (X : K[X]) • t = 0 ↔ ∃ a : K, t = (Polynomial.C a : K[X]) • Submodule.Quotient.mk (T (-1)) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  have hmem {g : K[T;T⁻¹]} :
      g ∈ LinearMap.range (Algebra.linearMap K[X] K[T;T⁻¹]) ↔
        g ∈ Set.range (toLaurent : K[X] → K[T;T⁻¹]) := by
    rw [LinearMap.mem_range, coe_algebraLinearMap_eq_toLaurent, Set.mem_range]
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, X_smul_eq_T_one_mul, hmem,
    T_one_mul_mem_range_toLaurent_iff]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨f.coeff (-1), ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_toLaurent_mul, toLaurent_C,
      hmem]
    exact ⟨p, eq_sub_of_add_eq hp⟩
  · rintro ⟨a, ha⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_toLaurent_mul, toLaurent_C,
      hmem] at ha
    obtain ⟨p, hp⟩ := ha
    have hcoeff : f.coeff (-1) = a := by
      simpa [-coeff_toLaurent, coeff_toLaurent_eq_zero_of_neg _ neg_one_lt_zero, sub_eq_zero] using
        (congrArg (fun g : K[T;T⁻¹] => g.coeff (-1)) hp).symm
    exact ⟨p, by rw [hcoeff, hp, sub_add_cancel]⟩

end LaurentPolynomial
