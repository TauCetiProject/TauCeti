/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.SingleLabel.Basic
public import TauCeti.KnotTheory.Foam.CircleAlgebra.Grading
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.RingTheory.Polynomial.Vieta
import TauCeti.Algebra.Ring.Parity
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

* `TauCeti.CircleAlgebra.coefficientSpecialization R N P` is the `R`-algebra map attached to a
  polynomial `P = xᴺ + p₁xᴺ⁻¹ + ⋯ + p_N`, sending `e_k` to `(−1)ᵏ p_k`.
* `TauCeti.CircleAlgebra.coefficientSpecializationEquiv` is the bijection `φ ↦ φ(P_N)` between
  `R`-algebra maps `R[e₁, …, e_N] → S` and Mathlib's `Polynomial.MonicDegreeEq S N`, with inverse
  `coefficientSpecialization`. Its two halves are
  `TauCeti.CircleAlgebra.map_singleLabelPolynomial_coefficientSpecialization` (the specialization
  of a monic `P` of degree `N` carries `P_N` to `P`) and
  `TauCeti.CircleAlgebra.coefficientSpecialization_map_singleLabelPolynomial` (every coefficient
  system is the specialization of its polynomial). Specializing along `P_N` itself is the
  identity (`TauCeti.CircleAlgebra.coefficientSpecialization_singleLabelPolynomial`).
* `TauCeti.CircleAlgebra.coefficientSpecialization_map` and
  `TauCeti.CircleAlgebra.coefficientSpecializationEquiv_comp`: the bijection is natural in `S`,
  that is, following a specialization by an algebra map `g : S → T` is the specialization of the
  image polynomial.
* `TauCeti.CircleAlgebra.forall_map_mem_coefficientGrading_iff`: for a graded `S`, a coefficient
  system is homogeneous for the grading `deg e_k = 2k` exactly when the coefficient `p_k` of
  `φ(P_N)` has degree `2k`.
* `TauCeti.CircleAlgebra.coefficientSpecialization_prod_X_sub_C`,
  `TauCeti.CircleAlgebra.map_singleLabelPolynomial_coefficientSpecialization_prod_X_sub_C` and
  `TauCeti.CircleAlgebra.map_singleLabelPolynomial_aeval_esymm`: the specialization of a split
  polynomial `∏ⱼ (x − rⱼ)` sends `e_k` to the elementary symmetric function `e_k(r)` and `P_N` to
  `∏ⱼ (x − rⱼ)`; in particular `P_N(x) = ∏ⱼ (x − Xⱼ)` under `e_k ↦ e_k(X₁, …, X_N)`.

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

/-! ### Specialization along a polynomial -/

variable {S : Type*} [CommRing S] [Algebra R S]

/-- The image of the circle polynomial under a coefficient system `φ` has coefficient
`(−1)^(i+1) φ(e_(i+1))` in degree `N-(i+1)`. -/
theorem coeff_map_singleLabelPolynomial_sub_succ (φ : MvPolynomial (Fin N) R →ₐ[R] S)
    (i : Fin N) :
    ((singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S)).coeff (N - (i.val + 1)) =
      (-1) ^ (i.val + 1) * φ (X i) := by
  simp [Polynomial.coeff_map, singleLabelPolynomial_coeff_sub_succ]

/-- The **coefficient specialization** of the equivariant coefficient ring `R[e₁, …, e_N]` along
a polynomial `P = xᴺ + p₁xᴺ⁻¹ + ⋯ + p_N` over an `R`-algebra `S`: the `R`-algebra map
`e_k ↦ (−1)ᵏ p_k`. Only the coefficients of `P` below degree `N` enter; for `P` monic of degree
`N` it carries the circle polynomial to `P`
(`map_singleLabelPolynomial_coefficientSpecialization`). -/
def coefficientSpecialization (P : S[X]) : MvPolynomial (Fin N) R →ₐ[R] S :=
  aeval fun i ↦ (-1) ^ (i.val + 1) * P.coeff (N - (i.val + 1))

/-- The coefficient specialization sends `e_(i+1)` to `(−1)^(i+1)` times the coefficient of
`x^(N-(i+1))`. -/
@[simp] theorem coefficientSpecialization_X (P : S[X]) (i : Fin N) :
    coefficientSpecialization R N P (X i) = (-1) ^ (i.val + 1) * P.coeff (N - (i.val + 1)) :=
  aeval_X _ _

variable {N} in
/-- Below degree `N`, a coefficient of `P` is recovered from its coefficient specialization:
writing `k = N - (i + 1)`, the two signs `(-1)^(i+1)` cancel. -/
private theorem coeff_eq_neg_one_pow_mul_coefficientSpecialization_X (P : S[X]) {k : ℕ}
    (hk : k < N) :
    P.coeff k = (-1) ^ (N - k) *
      coefficientSpecialization R N P (X ⟨N - (k + 1), by omega⟩) := by
  rw [coefficientSpecialization_X, show N - (N - (k + 1) + 1) = k by omega,
    show N - (k + 1) + 1 = N - k by omega, neg_one_pow_mul_neg_one_pow_mul]

variable {R N} in
/-- Two coefficient specializations agree when the polynomials agree below degree `N`. -/
theorem coefficientSpecialization_eq_coefficientSpecialization_iff {P Q : S[X]} :
    coefficientSpecialization R N P = coefficientSpecialization R N Q ↔
      ∀ k < N, P.coeff k = Q.coeff k := by
  constructor
  · intro h k hk
    rw [coeff_eq_neg_one_pow_mul_coefficientSpecialization_X R P hk,
      coeff_eq_neg_one_pow_mul_coefficientSpecialization_X R Q hk, h]
  · intro h
    ext i
    simp [h _ (by omega : N - (i.val + 1) < N)]

/-- The coefficient specialization of the image of a polynomial under an algebra map `g` is `g`
after the coefficient specialization of the polynomial. -/
theorem coefficientSpecialization_map {T : Type*} [CommRing T] [Algebra R T] (g : S →ₐ[R] T)
    (P : S[X]) :
    coefficientSpecialization R N (P.map (g : S →+* T)) =
      g.comp (coefficientSpecialization R N P) := by
  ext i
  simp [Polynomial.coeff_map]

/-- **Every coefficient system is the coefficient specialization of its polynomial**: `φ` is
recovered from the image `φ(P_N)` of the circle polynomial. -/
@[simp] theorem coefficientSpecialization_map_singleLabelPolynomial
    (φ : MvPolynomial (Fin N) R →ₐ[R] S) :
    coefficientSpecialization R N
      ((singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S)) = φ := by
  ext i
  rw [coefficientSpecialization_X, coeff_map_singleLabelPolynomial_sub_succ,
    neg_one_pow_mul_neg_one_pow_mul]

/-- **Specializing along the circle polynomial is the identity**: the circle polynomial is the
universal element of the equivariant coefficient ring. -/
@[simp] theorem coefficientSpecialization_singleLabelPolynomial :
    coefficientSpecialization R N (singleLabelPolynomial R N) = AlgHom.id R _ := by
  ext i
  rw [coefficientSpecialization_X, singleLabelPolynomial_coeff_sub_succ,
    neg_one_pow_mul_neg_one_pow_mul, AlgHom.id_apply]

variable (S) in
/-- **The universal coefficient ring**: an `R`-algebra map `φ : R[e₁, …, e_N] → S` is the same as
a monic polynomial of degree `N` over `S`, by `φ ↦ φ(P_N)`, the image of the circle polynomial.
The inverse is `coefficientSpecialization`. -/
def coefficientSpecializationEquiv :
    (MvPolynomial (Fin N) R →ₐ[R] S) ≃ Polynomial.MonicDegreeEq S N where
  toFun φ := ⟨(singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S),
    by simp [Polynomial.coeff_map],
    fun i hi ↦ by simp [Polynomial.coeff_map, singleLabelPolynomial_coeff_eq_zero R N hi]⟩
  invFun P := coefficientSpecialization R N P.val
  left_inv := coefficientSpecialization_map_singleLabelPolynomial R N
  right_inv P := by
    apply Subtype.ext
    ext k
    rcases lt_or_ge k N with hk | hk
    · rw [coeff_eq_neg_one_pow_mul_coefficientSpecialization_X R _ hk,
        coeff_eq_neg_one_pow_mul_coefficientSpecialization_X R P.val hk,
        coefficientSpecialization_map_singleLabelPolynomial]
    · simp only [Polynomial.coeff_map]
      rcases hk.eq_or_lt with rfl | hk
      · simp [P.property.1]
      · simp [singleLabelPolynomial_coeff_eq_zero R N hk, P.property.2 k hk]

/-- The polynomial of a coefficient system is the image of the circle polynomial. -/
@[simp] theorem coe_coefficientSpecializationEquiv_apply (φ : MvPolynomial (Fin N) R →ₐ[R] S) :
    (coefficientSpecializationEquiv R N S φ : S[X]) =
      (singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S) :=
  (rfl)

/-- The coefficient system of a monic polynomial of degree `N` is its coefficient
specialization. -/
@[simp] theorem coefficientSpecializationEquiv_symm_apply (P : Polynomial.MonicDegreeEq S N) :
    (coefficientSpecializationEquiv R N S).symm P = coefficientSpecialization R N P.val :=
  (rfl)

/-- **The coefficient specialization of a monic polynomial `P` of degree `N` carries the circle
polynomial to `P`.** -/
theorem map_singleLabelPolynomial_coefficientSpecialization {P : S[X]} (hP : P.Monic)
    (hN : P.natDegree = N) :
    (singleLabelPolynomial R N).map
      (coefficientSpecialization R N P : MvPolynomial (Fin N) R →+* S) = P := by
  simpa using congr_arg Subtype.val
    ((coefficientSpecializationEquiv R N S).apply_symm_apply (.mk P hP hN))

/-- A coefficient system followed by an algebra map `g` has the image polynomial under `g`. -/
theorem coefficientSpecializationEquiv_comp {T : Type*} [CommRing T] [Algebra R T]
    (φ : MvPolynomial (Fin N) R →ₐ[R] S) (g : S →ₐ[R] T) :
    coefficientSpecializationEquiv R N T (g.comp φ) =
      (coefficientSpecializationEquiv R N S φ).map (g : S →+* T) :=
  Subtype.ext (by simp [Polynomial.map_map, AlgHom.comp_toRingHom])

/-! ### Graded coefficient systems -/

/-- **Graded coefficient systems.** For a graded `R`-algebra `S`, an `R`-algebra map
`φ : R[e₁, …, e_N] → S` carries the degree-`d` part (with `deg e_k = 2k`) into the degree-`d`
part of `S` for every `d` exactly when, for every `1 ≤ k ≤ N`, the coefficient of `x^(N-k)` in
`φ(P_N)` has degree `2k`, the degree of `e_k` in `coefficientGrading`. -/
theorem forall_map_mem_coefficientGrading_iff (𝒮 : ℤ → Submodule R S) [SetLike.GradedMonoid 𝒮]
    (φ : MvPolynomial (Fin N) R →ₐ[R] S) :
    (∀ ⦃d : ℤ⦄ ⦃p : MvPolynomial (Fin N) R⦄, p ∈ coefficientGrading R N d → φ p ∈ 𝒮 d) ↔
      ∀ i : Fin N, ((singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S)).coeff
        (N - (i.val + 1)) ∈ 𝒮 (2 * (i.val + 1 : ℤ)) := by
  -- The coefficient of `x^(N-(i+1))` is `(-1)^(i+1) φ(e_(i+1))`, and `(-1)^(i+1)` is a scalar.
  have hcoeff (i : Fin N) : ((singleLabelPolynomial R N).map
      (φ : MvPolynomial (Fin N) R →+* S)).coeff (N - (i.val + 1)) =
        ((-1 : R) ^ (i.val + 1)) • φ (X i) := by
    rw [coeff_map_singleLabelPolynomial_sub_succ, Algebra.smul_def]
    simp
  simp_rw [hcoeff]
  constructor
  · intro h i
    exact Submodule.smul_mem _ _
      (h ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_X R _ i)))
  · intro h d p hp
    have hX (i : Fin N) : φ (X i) ∈ 𝒮 (2 * (i.val + 1 : ℤ)) := by
      simpa [smul_smul, ← mul_pow] using Submodule.smul_mem _ ((-1 : R) ^ (i.val + 1)) (h i)
    rw [aeval_unique φ]
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hp |>.aeval_mem hX

/-! ### Split polynomials -/

/-- **Vieta's formulas for coefficient systems.** The coefficient specialization of the split
polynomial `∏ⱼ (x − rⱼ)` sends `e_k` to the elementary symmetric function `e_k(r₁, …, r_N)`. -/
theorem coefficientSpecialization_prod_X_sub_C (r : Fin N → S) :
    coefficientSpecialization R N (∏ j, (Polynomial.X - Polynomial.C (r j))) =
      aeval fun i : Fin N ↦ aeval r (esymm (Fin N) R (i.val + 1)) := by
  ext i
  rw [coefficientSpecialization_X, aeval_X,
    aeval_esymm_eq_coeff_prod_X_sub_C r (by simp only [Fintype.card_fin]; omega), Fintype.card_fin]

/-- The coefficient specialization along the split polynomial `∏ⱼ (x − rⱼ)` carries the circle
polynomial to `∏ⱼ (x − rⱼ)`. -/
theorem map_singleLabelPolynomial_coefficientSpecialization_prod_X_sub_C (r : Fin N → S) :
    (singleLabelPolynomial R N).map
        (coefficientSpecialization R N (∏ j, (Polynomial.X - Polynomial.C (r j))) :
          MvPolynomial (Fin N) R →+* S) =
      ∏ j, (Polynomial.X - Polynomial.C (r j)) := by
  nontriviality S
  exact map_singleLabelPolynomial_coefficientSpecialization R N
    (Polynomial.monic_prod_X_sub_C _ _) (by simp)

/-- The circle polynomial is `∏ⱼ (x − Xⱼ)` under the map `e_k ↦ e_k(X₁, …, X_N)` to the
polynomial ring in `N` roots. -/
theorem map_singleLabelPolynomial_aeval_esymm :
    (singleLabelPolynomial R N).map
        (aeval (R := R) fun i : Fin N ↦ esymm (Fin N) R (i.val + 1) :
          MvPolynomial (Fin N) R →+* MvPolynomial (Fin N) R) =
      ∏ j, (Polynomial.X - Polynomial.C (X j)) := by
  have h := coefficientSpecialization_prod_X_sub_C R N (X : Fin N → MvPolynomial (Fin N) R)
  simp only [aeval_X_left_apply] at h
  rw [← h]
  exact map_singleLabelPolynomial_coefficientSpecialization_prod_X_sub_C R N X

end TauCeti.CircleAlgebra
