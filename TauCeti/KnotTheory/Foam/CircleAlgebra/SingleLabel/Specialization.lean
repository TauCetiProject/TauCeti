/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.SingleLabel.Basic
public import TauCeti.KnotTheory.Foam.CircleAlgebra.Grading
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Specializations of the equivariant coefficient ring

The equivariant coefficient ring `R[e₁, …, e_N]` of the one-labelled circle is the universal
`R`-algebra carrying a monic polynomial of degree `N`, and its universal element is the circle
polynomial `P_N(x) = xᴺ − e₁xᴺ⁻¹ + ⋯ + (−1)ᴺe_N` (`TauCeti.CircleAlgebra.singleLabelPolynomial`).
Thus an `R`-algebra map `φ : R[e₁, …, e_N] → S`, a *coefficient system*, is the same thing as
the monic polynomial `φ(P_N)` of degree `N` over `S`, the polynomial whose quotient `S[x]/(φ(P_N))`
is the specialized one-labelled circle. For `R = ℤ`, `R`-algebra maps are all ring maps
(`RingHom.equivIntAlgHom`).

* `TauCeti.CircleAlgebra.specialization R N P` is the `R`-algebra map attached to a polynomial
  `P = xᴺ + p₁xᴺ⁻¹ + ⋯ + p_N`, sending `e_k` to `(−1)ᵏ p_k`.
* `TauCeti.CircleAlgebra.specializationEquiv` is the bijection `φ ↦ φ(P_N)` between
  `R`-algebra maps `R[e₁, …, e_N] → S` and Mathlib's `Polynomial.MonicDegreeEq S N`, with inverse
  `specialization`; `TauCeti.CircleAlgebra.map_singleLabelPolynomial_specialization` is its
  defining property for a monic `P` of degree `N`.
* `TauCeti.CircleAlgebra.specialization_map` and `TauCeti.CircleAlgebra.specializationEquiv_comp`:
  following a specialization by an algebra map `g : S → T` is the specialization of the image
  polynomial, so every construction over a coefficient system is a base change of the universal
  one.
* `TauCeti.CircleAlgebra.forall_map_mem_coefficientGrading_iff`: for a graded `S`, a coefficient
  system is homogeneous for the grading `deg e_k = 2k` exactly when the coefficient `p_k` of
  `φ(P_N)` has degree `2k` (the foam degree; the quantum degree is its negative).
* `TauCeti.CircleAlgebra.specialization_prod_X_sub_C` and
  `TauCeti.CircleAlgebra.map_singleLabelPolynomial_aeval_esymm`: the specialization of a split
  polynomial `∏ⱼ (x − rⱼ)` sends `e_k` to the elementary symmetric function `e_k(r)`; in particular
  `P_N(x) = ∏ⱼ (x − Xⱼ)` under `e_k ↦ e_k(X₁, …, X_N)`.

The bijection is the representability of monic polynomials of degree `N` by a polynomial ring,
Mathlib's `MvPolynomial.mapEquivMonic`, rewritten in the signed elementary coordinates of the
circle polynomial, in which the variable `e_k` is the coefficient of `xᴺ⁻ᵏ` up to the sign `(−1)ᵏ`.
The circle polynomial and its equivariant coefficient ring follow H. Wu, *Equivariant colored
sl(N)-homology for links*, arXiv:1002.2662v2, §2.3.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial
open scoped Polynomial

variable (R : Type*) [CommRing R] (N : ℕ)

/-! ### The coefficients of the circle polynomial -/

/-- The circle polynomial has leading coefficient `1` in degree `N`. -/
@[simp] theorem singleLabelPolynomial_coeff_self : (singleLabelPolynomial R N).coeff N = 1 := by
  simp [singleLabelPolynomial_coeff R N N le_rfl]

/-- The coefficient of `x^(N-k)` in the circle polynomial is `(-1)^k e_k`, for `1 ≤ k ≤ N`;
the variable `i : Fin N` is `e_(i+1)`. -/
theorem singleLabelPolynomial_coeff_sub_succ (i : Fin N) :
    (singleLabelPolynomial R N).coeff (N - (i.val + 1)) = (-1) ^ (i.val + 1) * X i := by
  rw [singleLabelPolynomial_coeff R N _ (Nat.sub_le _ _),
    Nat.sub_sub_self (Nat.succ_le_of_lt i.isLt), chernPolynomial_coeff_succ]

/-- The circle polynomial has no coefficients above degree `N`. -/
theorem singleLabelPolynomial_coeff_eq_zero {i : ℕ} (hi : N < i) :
    (singleLabelPolynomial R N).coeff i = 0 := by
  nontriviality R
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hi)

/-! ### Specialization along a polynomial -/

variable {S : Type*} [CommRing S] [Algebra R S]

/-- The **specialization** of the equivariant coefficient ring `R[e₁, …, e_N]` along a polynomial
`P = xᴺ + p₁xᴺ⁻¹ + ⋯ + p_N` over an `R`-algebra `S`: the `R`-algebra map `e_k ↦ (−1)ᵏ p_k`.
Only the coefficients of `P` below degree `N` enter; for `P` monic of degree `N` it carries the
circle polynomial to `P` (`map_singleLabelPolynomial_specialization`). -/
def specialization (P : S[X]) : MvPolynomial (Fin N) R →ₐ[R] S :=
  aeval fun i ↦ (-1) ^ (i.val + 1) * P.coeff (N - (i.val + 1))

/-- The specialization sends `e_(i+1)` to `(−1)^(i+1)` times the coefficient of `x^(N-(i+1))`. -/
@[simp] theorem specialization_X (P : S[X]) (i : Fin N) :
    specialization R N P (X i) = (-1) ^ (i.val + 1) * P.coeff (N - (i.val + 1)) :=
  aeval_X _ _

variable {R N} in
/-- Two specializations agree when the polynomials agree below degree `N`. -/
theorem specialization_eq_specialization_iff {P Q : S[X]} :
    specialization R N P = specialization R N Q ↔ ∀ k < N, P.coeff k = Q.coeff k := by
  constructor
  · intro h k hk
    have h' := congr($h (X ⟨N - (k + 1), by omega⟩))
    simp only [specialization_X] at h'
    have hk' : N - (N - (k + 1) + 1) = k := by omega
    rw [hk'] at h'
    simpa only [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow] using
      congr((-1) ^ (N - (k + 1) + 1) * $h')
  · intro h
    ext i
    simp [h _ (by omega : N - (i.val + 1) < N)]

/-- The specialization of the image of a polynomial under an algebra map `g` is `g` after the
specialization of the polynomial. -/
theorem specialization_map {T : Type*} [CommRing T] [Algebra R T] (g : S →ₐ[R] T) (P : S[X]) :
    specialization R N (P.map (g : S →+* T)) = g.comp (specialization R N P) := by
  ext i
  simp [Polynomial.coeff_map]

variable (S) in
/-- **The universal coefficient ring**: an `R`-algebra map `φ : R[e₁, …, e_N] → S` is the same as
a monic polynomial of degree `N` over `S`, by `φ ↦ φ(P_N)`, the image of the circle polynomial.
The inverse is `specialization`. -/
def specializationEquiv : (MvPolynomial (Fin N) R →ₐ[R] S) ≃ Polynomial.MonicDegreeEq S N where
  toFun φ := ⟨(singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S),
    by simp [Polynomial.coeff_map],
    fun i hi ↦ by simp [Polynomial.coeff_map, singleLabelPolynomial_coeff_eq_zero R N hi]⟩
  invFun P := specialization R N P.val
  left_inv φ := by
    ext i
    simp only [specialization_X, Polynomial.coeff_map, singleLabelPolynomial_coeff_sub_succ,
      RingHom.coe_coe, map_mul, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow, neg_mul_neg,
      one_mul, one_pow]
  right_inv P := by
    apply Subtype.ext
    ext k
    simp only [Polynomial.coeff_map]
    rcases lt_or_ge k N with hk | hk
    · -- Below degree `N`, write `k = N - (i + 1)` and cancel the two signs `(-1)^(i+1)`.
      obtain ⟨i, rfl⟩ : ∃ i : Fin N, N - (i.val + 1) = k :=
        ⟨⟨N - (k + 1), by omega⟩, by simp; omega⟩
      simp only [singleLabelPolynomial_coeff_sub_succ, RingHom.coe_coe, map_mul, map_pow, map_neg,
        map_one, specialization_X, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]
    · rcases hk.eq_or_lt with rfl | hk
      · simp [P.property.1]
      · simp [singleLabelPolynomial_coeff_eq_zero R N hk, P.property.2 k hk]

/-- The polynomial of a coefficient system is the image of the circle polynomial. -/
@[simp] theorem coe_specializationEquiv_apply (φ : MvPolynomial (Fin N) R →ₐ[R] S) :
    (specializationEquiv R N S φ : S[X]) =
      (singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S) :=
  (rfl)

/-- The coefficient system of a monic polynomial of degree `N` is its specialization. -/
@[simp] theorem specializationEquiv_symm_apply (P : Polynomial.MonicDegreeEq S N) :
    (specializationEquiv R N S).symm P = specialization R N P.val :=
  (rfl)

/-- **The specialization of a monic polynomial `P` of degree `N` carries the circle polynomial
to `P`.** -/
theorem map_singleLabelPolynomial_specialization {P : S[X]} (hP : P.Monic)
    (hN : P.natDegree = N) :
    (singleLabelPolynomial R N).map (specialization R N P : MvPolynomial (Fin N) R →+* S) = P :=
  congr(Subtype.val
    $((specializationEquiv R N S).apply_symm_apply (Polynomial.MonicDegreeEq.mk P hP hN)))

/-- A coefficient system followed by an algebra map `g` has the image polynomial under `g`. -/
theorem specializationEquiv_comp {T : Type*} [CommRing T] [Algebra R T]
    (φ : MvPolynomial (Fin N) R →ₐ[R] S) (g : S →ₐ[R] T) :
    specializationEquiv R N T (g.comp φ) = (specializationEquiv R N S φ).map (g : S →+* T) :=
  Subtype.ext (Polynomial.map_map _ _ _).symm

/-! ### Graded coefficient systems -/

/-- **Graded coefficient systems.** For a graded `R`-algebra `S`, an `R`-algebra map
`φ : R[e₁, …, e_N] → S` carries the degree-`d` part (with `deg e_k = 2k`) into the degree-`d`
part of `S` for every `d` exactly when, for every `1 ≤ k ≤ N`, the coefficient of `x^(N-k)` in
`φ(P_N)` has degree `2k`. These are foam degrees, as in `coefficientGrading`; the quantum degree
is their negative, so `e_k` and `p_k` have quantum degree `−2k`. -/
theorem forall_map_mem_coefficientGrading_iff (𝒮 : ℤ → Submodule R S) [SetLike.GradedMonoid 𝒮]
    (φ : MvPolynomial (Fin N) R →ₐ[R] S) :
    (∀ ⦃d : ℤ⦄ ⦃p : MvPolynomial (Fin N) R⦄, p ∈ coefficientGrading R N d → φ p ∈ 𝒮 d) ↔
      ∀ i : Fin N, ((singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S)).coeff
        (N - (i.val + 1)) ∈ 𝒮 (2 * (i.val + 1 : ℤ)) := by
  -- The coefficient of `x^(N-(i+1))` is `(-1)^(i+1) φ(e_(i+1))`, and `(-1)^(i+1)` is a scalar.
  have hcoeff (i : Fin N) : ((singleLabelPolynomial R N).map
      (φ : MvPolynomial (Fin N) R →+* S)).coeff (N - (i.val + 1)) =
        ((-1 : R) ^ (i.val + 1)) • φ (X i) := by
    rw [Polynomial.coeff_map, singleLabelPolynomial_coeff_sub_succ, RingHom.coe_coe, map_mul,
      map_pow, map_neg, map_one, ← map_one (algebraMap R S), ← map_neg, ← map_pow,
      ← Algebra.smul_def]
  simp_rw [hcoeff]
  constructor
  · intro h i
    exact Submodule.smul_mem _ _ (h (isWeightedHomogeneous_X R _ i))
  · intro h d p hp
    have hX (i : Fin N) : φ (X i) ∈ 𝒮 (2 * (i.val + 1 : ℤ)) := by
      simpa [smul_smul, ← mul_pow] using Submodule.smul_mem _ ((-1 : R) ^ (i.val + 1)) (h i)
    rw [aeval_unique φ]
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hp |>.aeval_mem hX

/-! ### Split polynomials -/

/-- **Vieta's formulas for coefficient systems.** The specialization of the split polynomial
`∏ⱼ (x − rⱼ)` sends `e_k` to the elementary symmetric function `e_k(r₁, …, r_N)`. -/
theorem specialization_prod_X_sub_C (r : Fin N → S) :
    specialization R N (∏ j, (Polynomial.X - Polynomial.C (r j))) =
      aeval fun i : Fin N ↦ aeval r (esymm (Fin N) R (i.val + 1)) := by
  ext i
  have hprod : ∏ j, (Polynomial.X - Polynomial.C (r j)) =
      ((Finset.univ.val.map r).map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.map_map]
    rfl
  have hk : N - (i.val + 1) ≤ Multiset.card (Finset.univ.val.map r) := by simp
  rw [specialization_X, aeval_X, aeval_esymm_eq_multiset_esymm, hprod,
    Multiset.prod_X_sub_C_coeff _ hk]
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
    Nat.sub_sub_self (Nat.succ_le_of_lt i.isLt), ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
    one_pow]

/-- The circle polynomial is `∏ⱼ (x − Xⱼ)` under the map `e_k ↦ e_k(X₁, …, X_N)` to the
polynomial ring in `N` roots. -/
theorem map_singleLabelPolynomial_aeval_esymm :
    (singleLabelPolynomial R N).map
        (aeval (R := R) fun i : Fin N ↦ esymm (Fin N) R (i.val + 1) :
          MvPolynomial (Fin N) R →+* MvPolynomial (Fin N) R) =
      ∏ j, (Polynomial.X - Polynomial.C (X j)) := by
  nontriviality R
  have h := specialization_prod_X_sub_C R N (X : Fin N → MvPolynomial (Fin N) R)
  simp only [aeval_X_left_apply] at h
  rw [← h]
  exact map_singleLabelPolynomial_specialization R N (Polynomial.monic_prod_X_sub_C _ _)
    (by simp)

end TauCeti.CircleAlgebra
