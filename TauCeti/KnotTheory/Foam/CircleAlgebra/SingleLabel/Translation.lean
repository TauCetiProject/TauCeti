/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.SingleLabel.Specialization
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Translating the universal circle polynomial

Substitution of `X + a` for `X` in the circle polynomial induces an automorphism of the
equivariant coefficient ring. Specializing after this automorphism gives the Taylor translate
of the specialized polynomial. The signed binomial formula computes the translated
coefficients. The grading is preserved when the scalar has degree `d` and the coefficient
`e_k` has degree `k • d`. In particular, take foam degree `d = 2` or quantum degree `d = -2`.

The construction uses `coefficientSpecialization` and Mathlib's `Polynomial.taylor`.
The generator formula uses the Taylor coefficient expansion `Polynomial.coeff_taylor_eq_sum`.
For the affine action on elementary coefficients, see H. Wu, *Generic deformations of the
colored sl(N)-homology for links*, arXiv:1011.2254, §3.3, Lemma 3.4.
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
    (singleLabelPolynomial R N).map (coefficientTranslationHom R N a :
        MvPolynomial (Fin N) R →+* MvPolynomial (Fin N) R) =
      Polynomial.taylor (C a) (singleLabelPolynomial R N) := by
  nontriviality R
  rw [coefficientTranslationHom]
  apply map_singleLabelPolynomial_coefficientSpecialization R N
  · simpa [Polynomial.Monic] using singleLabelPolynomial_monic R N
  · simp

/-- Translating coefficients by `a` and then specializing is the specialization of
the translated polynomial. -/
private theorem comp_coefficientTranslationHom {S : Type*} [CommRing S] [Algebra R S]
    (φ : MvPolynomial (Fin N) R →ₐ[R] S) (a : R) :
    φ.comp (coefficientTranslationHom R N a) =
      coefficientSpecialization R N (Polynomial.taylor (algebraMap R S a)
        ((singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S))) := by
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

private theorem coefficientTranslation_toAlgHom (a : R) :
    (coefficientTranslation R N a).toAlgHom = coefficientTranslationHom R N a :=
  AlgEquiv.toAlgHom_ofAlgHom _ _ _ _

/-- The coefficient automorphism sends the universal polynomial `P(X)` to `P(X + a)`. -/
@[simp] theorem map_singleLabelPolynomial_coefficientTranslation (a : R) :
    (singleLabelPolynomial R N).map
        (coefficientTranslation R N a : MvPolynomial (Fin N) R →+* MvPolynomial (Fin N) R) =
      Polynomial.taylor (C a) (singleLabelPolynomial R N) := by
  rw [← AlgEquiv.toAlgHom_toRingHom, coefficientTranslation_toAlgHom]
  exact map_singleLabelPolynomial_coefficientTranslationHom R N a

/-- Specializing after the automorphism translates the specialized polynomial. -/
theorem comp_coefficientTranslation {S : Type*} [CommRing S] [Algebra R S]
    (φ : MvPolynomial (Fin N) R →ₐ[R] S) (a : R) :
    φ.comp (coefficientTranslation R N a).toAlgHom =
      coefficientSpecialization R N (Polynomial.taylor (algebraMap R S a)
        ((singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S))) := by
  rw [coefficientTranslation_toAlgHom, comp_coefficientTranslationHom]

/-- Translation by zero is the identity coefficient automorphism. -/
@[simp] theorem coefficientTranslation_zero : coefficientTranslation R N 0 = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  rw [coefficientTranslation_toAlgHom, coefficientTranslationHom_zero, AlgEquiv.refl_toAlgHom]

/-- Reversing the change of coefficients translates by the opposite scalar. -/
@[simp] theorem coefficientTranslation_symm (a : R) :
    (coefficientTranslation R N a).symm = coefficientTranslation R N (-a) := by
  simp only [coefficientTranslation, AlgEquiv.ofAlgHom_symm, neg_neg]

/-- Successive translations add their translating scalars. -/
theorem coefficientTranslation_trans (a b : R) :
    (coefficientTranslation R N a).trans (coefficientTranslation R N b) =
      coefficientTranslation R N (a + b) := by
  apply AlgEquiv.ext
  intro p
  rw [AlgEquiv.trans_apply]
  simp only [← AlgEquiv.toAlgHom_apply, coefficientTranslation_toAlgHom,
    ← AlgHom.comp_apply, coefficientTranslationHom_comp, add_comm b a]

/-- Applying the translations by `a` and `b` in succession translates by `a + b`. -/
@[simp] theorem coefficientTranslation_apply_apply (a b : R) (p : MvPolynomial (Fin N) R) :
    coefficientTranslation R N b (coefficientTranslation R N a p) =
      coefficientTranslation R N (a + b) p := by
  rw [← AlgEquiv.trans_apply, coefficientTranslation_trans]

/-- If the original elementary coefficients are `e_j` with `e₀ = 1`, the translated
coefficient `e_k` is the sum of `(N-j).choose (k-j) • ((-a)^(k-j) * e_j)` over `0 ≤ j ≤ k`. -/
theorem coefficientSpecialization_taylor_X {S : Type*} [CommRing S] [Algebra R S]
    (φ : MvPolynomial (Fin N) R →ₐ[R] S) (a : S) (i : Fin N) :
    coefficientSpecialization R N
        (Polynomial.taylor a ((singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S)))
        (X i) =
      ∑ j ∈ Finset.range (i.val + 2), (N - j).choose (i.val + 1 - j) •
        ((-a) ^ (i.val + 1 - j) * (chernPolynomial fun l : Fin N ↦ φ (X l)).coeff j) := by
  let k := i.val + 1
  let m := N - k
  let P := (singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S)
  have hk : k ≤ N := Nat.succ_le_of_lt i.isLt
  have hm : m + k = N := Nat.sub_add_cancel hk
  have hdeg : P.natDegree < N + 1 := by
    nontriviality S
    let : Nontrivial R := (algebraMap R S).domain_nontrivial
    exact Polynomial.natDegree_map_le.trans_lt (by simp)
  let term (j : ℕ) := (j + m).choose m • (P.coeff (j + m) * a ^ j)
  have hsum : ∑ j ∈ Finset.range (k + 1), term j = ∑ j ∈ Finset.range (N + 1), term j := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk)) fun j _ hj ↦ ?_
    have hj' : N < j + m := by
      rw [Finset.mem_range, not_lt] at hj
      omega
    simp [term, P, Polynomial.coeff_map, singleLabelPolynomial_coeff_eq_zero R N hj']
  change coefficientSpecialization R N (Polynomial.taylor a P) (X i) = _
  rw [coefficientSpecialization_X, Polynomial.coeff_taylor_eq_sum hdeg]
  change (-1 : S) ^ k * (∑ j ∈ Finset.range (N + 1), term j) = _
  rw [← hsum, ← Finset.sum_range_reflect term, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hindex : k - j + m = N - j := by omega
  have hchoose : (N - j).choose m = (N - j).choose (k - j) :=
    Nat.choose_symm_of_eq_add (by omega)
  simp only [term, Nat.add_sub_cancel, hindex, hchoose, P]
  rw [Polynomial.coeff_map, singleLabelPolynomial_coeff R N _ (Nat.sub_le _ _),
    Nat.sub_sub_self (hjk.trans hk), map_mul, map_pow, map_neg, map_one, ← Polynomial.coeff_map,
    RingHom.map_chernPolynomial]
  change _ = (N - j).choose (k - j) •
    ((-a) ^ (k - j) * (chernPolynomial fun l : Fin N ↦ φ (X l)).coeff j)
  rw [neg_pow a, show (-1 : S) ^ k = (-1) ^ (k - j) * (-1) ^ j by
    rw [← pow_add, Nat.sub_add_cancel hjk]]
  simp only [nsmul_eq_mul, AlgHom.coe_toRingHom]
  have hsign : (-1 : S) ^ j * (-1) ^ j = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = (-1 : S) ^ (k - j) * ((-1) ^ j * (-1) ^ j) *
        ((N - j).choose (k - j) : S) * a ^ (k - j) *
        (chernPolynomial fun l : Fin N ↦ φ (X l)).coeff j := by ring
    _ = _ := by rw [hsign, mul_one]; ac_rfl

/-- The coefficient automorphism sends each elementary generator to its signed binomial
translation, where the constant coefficient of the Chern polynomial is one. -/
theorem coefficientTranslation_X (a : R) (i : Fin N) :
    coefficientTranslation R N a (X i) =
      ∑ j ∈ Finset.range (i.val + 2), (N - j).choose (i.val + 1 - j) •
        ((-C a) ^ (i.val + 1 - j) *
          (chernPolynomial (X : Fin N → MvPolynomial (Fin N) R)).coeff j) := by
  have h := coefficientSpecialization_taylor_X R N (AlgHom.id R _) (C a) i
  rw [← AlgEquiv.toAlgHom_apply, ← AlgHom.id_comp (coefficientTranslation R N a).toAlgHom,
    comp_coefficientTranslation]
  simpa only [MvPolynomial.algebraMap_eq, AlgHom.id_apply] using h

/-- Translating by a parameter of degree `d` preserves the degree `(i+1) • d` of each
elementary generator. Take `d = 2` for foam grading and `d = -2` for quantum grading. -/
theorem coefficientSpecialization_taylor_X_mem_grading {S Γ A : Type*}
    [CommRing S] [Algebra R S] [AddCommMonoid Γ] [SetLike A S] [AddSubgroupClass A S]
    (𝒮 : Γ → A) [SetLike.GradedMonoid 𝒮] (d : Γ)
    (φ : MvPolynomial (Fin N) R →ₐ[R] S)
    (hφ : ∀ i : Fin N, φ (X i) ∈ 𝒮 ((i.val + 1) • d)) {a : S} (ha : a ∈ 𝒮 d)
    (i : Fin N) :
    coefficientSpecialization R N
      (Polynomial.taylor a ((singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S)))
      (X i) ∈ 𝒮 ((i.val + 1) • d) := by
  rw [coefficientSpecialization_taylor_X]
  apply sum_mem
  intro j hj
  apply nsmul_mem
  have hchern := coeff_chernPolynomial_mem 𝒮 d hφ j
  have hprod := SetLike.mul_mem_graded
    (SetLike.pow_mem_graded (i.val + 1 - j) (neg_mem ha)) hchern
  have hj' : j ≤ i.val + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simpa only [← add_nsmul, Nat.sub_add_cancel hj'] using hprod

end TauCeti.CircleAlgebra
