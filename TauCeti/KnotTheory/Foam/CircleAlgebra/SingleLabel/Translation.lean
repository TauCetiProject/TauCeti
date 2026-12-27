/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.SingleLabel.Specialization
public import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# Translating the universal circle polynomial

Substitution of `X + a` for `X` in the circle polynomial induces an automorphism of the
equivariant coefficient ring. Specializing after this automorphism gives the Taylor translate
of the specialized polynomial. The signed binomial formula computes the translated
coefficients and gives their degrees when the translating scalar is homogeneous.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial
open scoped Polynomial

variable (R : Type*) [CommRing R] (N : ℕ)

/-- The coefficient endomorphism characterized by sending the circle polynomial to
its Taylor translate at the scalar `a`. -/
private def coefficientTranslationHom (a : R) :
    MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin N) R :=
  coefficientSpecialization R N (Polynomial.taylor (C a) (singleLabelPolynomial R N))

/-- The coefficient translation sends the universal polynomial `P(X)` to `P(X + a)`. -/
private theorem map_singleLabelPolynomial_coefficientTranslationHom (a : R) :
    (singleLabelPolynomial R N).map (coefficientTranslationHom R N a).toRingHom =
      Polynomial.taylor (C a) (singleLabelPolynomial R N) := by
  nontriviality R
  apply map_singleLabelPolynomial_coefficientSpecialization R N
  · simpa [Polynomial.Monic] using singleLabelPolynomial_monic R N
  · simp

/-- Translating coefficients by `a` and then specializing is the specialization of
the translated polynomial. -/
private theorem comp_coefficientTranslationHom {S : Type*} [CommRing S] [Algebra R S]
    (φ : MvPolynomial (Fin N) R →ₐ[R] S) (a : R) :
    φ.comp (coefficientTranslationHom R N a) =
      coefficientSpecialization R N (Polynomial.taylor (algebraMap R S a)
        ((singleLabelPolynomial R N).map φ.toRingHom)) := by
  rw [coefficientTranslationHom, ← coefficientSpecialization_map, Polynomial.map_taylor]
  simp [← algebraMap_eq]

/-- Translations of the equivariant coefficients form an additive family. -/
private theorem coefficientTranslationHom_comp (a b : R) :
    (coefficientTranslationHom R N a).comp (coefficientTranslationHom R N b) =
      coefficientTranslationHom R N (a + b) := by
  rw [comp_coefficientTranslationHom, map_singleLabelPolynomial_coefficientTranslationHom,
    Polynomial.taylor_taylor, coefficientTranslationHom]
  simp [algebraMap_eq, add_comm]

/-- Translation by zero fixes all equivariant coefficients. -/
private theorem coefficientTranslationHom_zero :
    coefficientTranslationHom R N 0 = AlgHom.id R _ := by
  simp [coefficientTranslationHom]

/-- Translation of the universal circle polynomial induces a coefficient-ring automorphism
whose inverse translates by the opposite scalar. -/
def coefficientTranslation (a : R) : MvPolynomial (Fin N) R ≃ₐ[R] MvPolynomial (Fin N) R :=
  AlgEquiv.ofAlgHom (coefficientTranslationHom R N a) (coefficientTranslationHom R N (-a))
    (by simp [coefficientTranslationHom_comp, coefficientTranslationHom_zero])
    (by simp [coefficientTranslationHom_comp, coefficientTranslationHom_zero])

/-- The coefficient automorphism sends the universal polynomial `P(X)` to `P(X + a)`. -/
@[simp] theorem map_singleLabelPolynomial_coefficientTranslation (a : R) :
    (singleLabelPolynomial R N).map
        (coefficientTranslation R N a : MvPolynomial (Fin N) R →+* MvPolynomial (Fin N) R) =
      Polynomial.taylor (C a) (singleLabelPolynomial R N) :=
  map_singleLabelPolynomial_coefficientTranslationHom R N a

/-- Specializing after the automorphism translates the specialized polynomial. -/
theorem comp_coefficientTranslation {S : Type*} [CommRing S] [Algebra R S]
    (φ : MvPolynomial (Fin N) R →ₐ[R] S) (a : R) :
    φ.comp (coefficientTranslation R N a).toAlgHom =
      coefficientSpecialization R N (Polynomial.taylor (algebraMap R S a)
        ((singleLabelPolynomial R N).map φ.toRingHom)) :=
  comp_coefficientTranslationHom R N φ a

/-- Translation by zero is the identity coefficient automorphism. -/
@[simp] theorem coefficientTranslation_zero : coefficientTranslation R N 0 = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro p
  exact DFunLike.congr_fun (coefficientTranslationHom_zero R N) p

/-- Reversing the change of coefficients translates by the opposite scalar. -/
@[simp] theorem coefficientTranslation_symm (a : R) :
    (coefficientTranslation R N a).symm = coefficientTranslation R N (-a) := by
  apply AlgEquiv.ext
  intro x
  rfl


/-- If the original elementary coefficients are `e_j` with `e₀ = 1`, the translated
coefficient `e_k` is the sum of `(N-j).choose (k-j) • ((-a)^(k-j) * e_j)` over `0 ≤ j ≤ k`. -/
theorem coefficientSpecialization_taylor_X {S : Type*} [CommRing S] [Algebra R S]
    (φ : MvPolynomial (Fin N) R →ₐ[R] S) (a : S) (i : Fin N) :
    coefficientSpecialization R N
        (Polynomial.taylor a ((singleLabelPolynomial R N).map φ.toRingHom)) (X i) =
      ∑ j ∈ Finset.range (i.val + 2), (N - j).choose (i.val + 1 - j) •
        ((-a) ^ (i.val + 1 - j) * (chernPolynomial fun l : Fin N ↦ φ (X l)).coeff j) := by
  let k := i.val + 1
  have hk : k ≤ N := i.isLt
  let p := (singleLabelPolynomial R N).map φ.toRingHom
  have hp : p.natDegree < N + 1 := by
    refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_)
    simp [p, Polynomial.coeff_map, singleLabelPolynomial_coeff_eq_zero R N hj]
  rw [coefficientSpecialization_X, Polynomial.coeff_taylor_eq_sum hp]
  let term (j : ℕ) := (j + (N - k)).choose (N - k) • (p.coeff (j + (N - k)) * a ^ j)
  have hsum : ∑ j ∈ Finset.range (k + 1), term j = ∑ j ∈ Finset.range (N + 1), term j := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk)) fun j _ hj ↦ ?_
    have hj' : N < j + (N - k) := by
      simp only [Finset.mem_range, not_lt] at hj
      omega
    simp [term, p, Polynomial.coeff_map, singleLabelPolynomial_coeff_eq_zero R N hj']
  rw [← hsum, Finset.mul_sum, ← Finset.sum_range_reflect _ (k + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hjN : (k + 1 - 1 - j) + (N - k) = N - j := by omega
  have hsign : (-1 : S) ^ k * (-1) ^ j = (-1) ^ (k - j) := by
    rw [← pow_add, show k + j = k - j + 2 * j by omega, neg_one_pow_add_two_mul]
  have hchoose : (N - j).choose (N - k) = (N - j).choose (k - j) := by
    rw [← Nat.choose_symm (by omega : k - j ≤ N - j)]
    congr 1
    omega
  have hchern : φ.toRingHom ((chernPolynomial (X : Fin N → MvPolynomial (Fin N) R)).coeff j) =
      (chernPolynomial fun l : Fin N ↦ φ (X l)).coeff j := by
    rw [← Polynomial.coeff_map, RingHom.map_chernPolynomial]
    rfl
  simp only [term, hjN, p, Polynomial.coeff_map]
  rw [singleLabelPolynomial_coeff R N _ (Nat.sub_le _ _),
    Nat.sub_sub_self (hjk.trans hk), map_mul, map_pow, map_neg, map_one, hchern, hchoose, neg_pow]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul]
  calc
    _ = ↑((N - j).choose (k - j)) * ((-1 : S) ^ k * (-1) ^ j) *
        (a ^ (k - j) * (chernPolynomial fun l : Fin N ↦ φ (X l)).coeff j) := by ring
    _ = _ := by rw [hsign]; ring

/-- Translating by a parameter of foam degree two preserves homogeneity of the
coefficient system, with the sign reversed in the quantum grading convention. -/
theorem coefficientSpecialization_taylor_mem {S : Type*} [CommRing S] [Algebra R S]
    (𝒮 : ℤ → Submodule R S) [SetLike.GradedMonoid 𝒮]
    (φ : MvPolynomial (Fin N) R →ₐ[R] S)
    (hφ : ∀ i : Fin N, φ (X i) ∈ 𝒮 (2 * (i.val + 1 : ℤ))) {a : S} (ha : a ∈ 𝒮 2)
    (i : Fin N) :
    coefficientSpecialization R N
      (Polynomial.taylor a ((singleLabelPolynomial R N).map φ.toRingHom)) (X i) ∈
        𝒮 (2 * (i.val + 1 : ℤ)) := by
  rw [coefficientSpecialization_taylor_X]
  apply Submodule.sum_mem
  intro j hj
  apply nsmul_mem
  have hchern := coeff_chernPolynomial_mem 𝒮 2
    (c := fun l : Fin N ↦ φ (X l))
    (fun l ↦ by simpa [nsmul_eq_mul, mul_comm] using hφ l) j
  have hprod := SetLike.mul_mem_graded
    (SetLike.pow_mem_graded (i.val + 1 - j) (Submodule.neg_mem _ ha)) hchern
  have hj' : j ≤ i.val + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hdegree : (i.val + 1 - j) • (2 : ℤ) + j • (2 : ℤ) = 2 * (i.val + 1 : ℤ) := by
    simp only [nsmul_eq_mul, Nat.cast_sub hj', Nat.cast_add, Nat.cast_one]
    omega
  exact hdegree ▸ hprod

/-- The coefficient automorphism sends each elementary generator to its signed binomial
translation, where the constant coefficient of the Chern polynomial is one. -/
theorem coefficientTranslation_X (a : R) (i : Fin N) :
    coefficientTranslation R N a (X i) =
      ∑ j ∈ Finset.range (i.val + 2), (N - j).choose (i.val + 1 - j) •
        ((-C a) ^ (i.val + 1 - j) *
          (chernPolynomial (X : Fin N → MvPolynomial (Fin N) R)).coeff j) := by
  have h := DFunLike.congr_fun (comp_coefficientTranslation R N (AlgHom.id R _) a) (X i)
  simpa [algebraMap_eq] using h.trans (coefficientSpecialization_taylor_X R N (AlgHom.id R _)
    (C a) i)

end TauCeti.CircleAlgebra
