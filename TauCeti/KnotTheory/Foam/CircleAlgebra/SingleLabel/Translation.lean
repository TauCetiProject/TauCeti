/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.SingleLabel.Specialization
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Translating the universal circle polynomial

Substitution of `X + a` for `X` in the circle polynomial induces an automorphism of the
equivariant coefficient ring. Specializing after this automorphism gives the Taylor translate
of the specialized polynomial. The signed binomial formula computes the translated
coefficients. The grading is preserved when the scalar has degree `d` and the coefficient
`e_k` has degree `k • d`. In particular, take foam degree `d = 2` or quantum degree `d = -2`.

The construction uses `coefficientSpecialization` and Mathlib's `Polynomial.taylor`.
The generator formula uses `TauCeti.eval_add_smul_one_esymm` after passing to root variables.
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

/-- The coefficient automorphism sends each elementary generator to its signed binomial
translation, where the constant coefficient of the Chern polynomial is one. -/
theorem coefficientTranslation_X (a : R) (i : Fin N) :
    coefficientTranslation R N a (X i) =
      ∑ j ∈ Finset.range (i.val + 2), (N - j).choose (i.val + 1 - j) •
        ((-C a) ^ (i.val + 1 - j) *
          (chernPolynomial (X : Fin N → MvPolynomial (Fin N) R)).coeff j) := by
  let e : MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin N) R :=
    aeval fun j : Fin N ↦ esymm (Fin N) R (j.val + 1)
  have he : Function.Injective e :=
    algebraicIndependent_iff_injective_aeval.mp
      (algebraicIndependent_esymm R (by simp : N ≤ Fintype.card (Fin N)))
  have hsplit : Polynomial.taylor (C a)
      (∏ j : Fin N, (Polynomial.X - Polynomial.C (X j))) =
        ∏ j : Fin N, (Polynomial.X - Polynomial.C (X j - C a)) := by
    simpa only [Finset.prod, Multiset.map_map, Function.comp_apply] using
      (Polynomial.multiset_prod_X_sub_C_map_sub
        (Finset.univ.val.map (X : Fin N → MvPolynomial (Fin N) R)) (C a)).symm
  have hchern (j : ℕ) :
      e ((chernPolynomial (X : Fin N → MvPolynomial (Fin N) R)).coeff j) =
        esymm (Fin N) R j := by
    have h := e.toRingHom.map_elementaryCoefficient (X : Fin N → MvPolynomial (Fin N) R) (j : ℤ)
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, e, aeval_X,
      elementaryCoefficient_esymm, esymmInt_natCast] at h
    simpa only [e, elementaryCoefficient_of_nonneg _ (Int.natCast_nonneg j),
      Int.toNat_natCast] using h
  have heval (μ : Fin N → MvPolynomial (Fin N) R) (j : ℕ) :
      eval μ (esymm (Fin N) (MvPolynomial (Fin N) R) j) = aeval μ (esymm (Fin N) R j) := by
    rw [← aeval_eq_eval, aeval_esymm_eq_multiset_esymm, aeval_esymm_eq_multiset_esymm]
  have hmap : (singleLabelPolynomial R N).map
      (e : MvPolynomial (Fin N) R →+* MvPolynomial (Fin N) R) =
      ∏ j : Fin N, (Polynomial.X - Polynomial.C (X j)) := by
    simpa only [e] using map_singleLabelPolynomial_aeval_esymm R N
  have hshift :
      (e.comp (coefficientTranslation R N a).toAlgHom) (X i) =
        aeval (fun j : Fin N ↦ X j - C a) (esymm (Fin N) R (i.val + 1)) := by
    rw [comp_coefficientTranslation, MvPolynomial.algebraMap_eq, hmap, hsplit,
      coefficientSpecialization_prod_X_sub_C, aeval_X]
  apply he
  rw [← AlgEquiv.toAlgHom_apply, ← AlgHom.comp_apply, hshift, ← heval]
  rw [show (fun j : Fin N ↦ X j - C a) = X + (-C a : MvPolynomial (Fin N) R) • 1 by
    ext j
    simp [sub_eq_add_neg], TauCeti.eval_add_smul_one_esymm]
  have hC : e (C a) = C a := by
    rw [← MvPolynomial.algebraMap_eq]
    exact e.commutes a
  simp only [Fintype.card_fin, map_sum, map_nsmul, map_mul, map_pow, map_neg, hC]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hchern, heval, aeval_X_left_apply, nsmul_eq_mul]
  ac_rfl

/-- If the original elementary coefficients are `e_j` with `e₀ = 1`, the translated
coefficient `e_k` is the sum of `(N-j).choose (k-j) • ((-a)^(k-j) * e_j)` over `0 ≤ j ≤ k`. -/
theorem coefficientSpecialization_taylor_X {S : Type*} [CommRing S] [Algebra R S]
    (φ : MvPolynomial (Fin N) R →ₐ[R] S) (a : S) (i : Fin N) :
    coefficientSpecialization R N
        (Polynomial.taylor a ((singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S)))
        (X i) =
      ∑ j ∈ Finset.range (i.val + 2), (N - j).choose (i.val + 1 - j) •
        ((-a) ^ (i.val + 1 - j) * (chernPolynomial fun l : Fin N ↦ φ (X l)).coeff j) := by
  let P := coefficientSpecializationEquiv R N S φ
  let ψ := coefficientSpecialization S N P.val
  have hpoly : (singleLabelPolynomial S N).map (ψ : MvPolynomial (Fin N) S →+* S) =
      (singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S) := by
    simpa only [coe_coefficientSpecializationEquiv_apply, coefficientSpecializationEquiv_symm_apply,
      P, ψ] using
      congrArg Subtype.val ((coefficientSpecializationEquiv S N S).apply_symm_apply P)
  have hX (l : Fin N) : ψ (X l) = φ (X l) := calc
    ψ (X l) = coefficientSpecialization R N P.val (X l) := by
      simp only [ψ, coefficientSpecialization_X]
    _ = φ (X l) := by
      simp only [P, coe_coefficientSpecializationEquiv_apply,
        coefficientSpecialization_map_singleLabelPolynomial]
  have hcoeff (j : ℕ) :
      ψ ((chernPolynomial (X : Fin N → MvPolynomial (Fin N) S)).coeff j) =
        (chernPolynomial fun l : Fin N ↦ φ (X l)).coeff j := by
    rw [← AlgHom.coe_toRingHom ψ, ← Polynomial.coeff_map, RingHom.map_chernPolynomial]
    simp only [AlgHom.coe_toRingHom, hX]
  have h := congrArg ψ (coefficientTranslation_X S N a i)
  rw [← AlgEquiv.toAlgHom_apply, ← AlgHom.comp_apply, comp_coefficientTranslation, hpoly,
    Algebra.algebraMap_self_apply, coefficientSpecialization_X] at h
  rw [coefficientSpecialization_X]
  simpa only [map_sum, map_nsmul, map_mul, map_pow, map_neg, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes, Algebra.algebraMap_self_apply, hcoeff] using h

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
