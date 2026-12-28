/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
public import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Detecting multi-place dual Weyl polynomials on invertible triangular matrices

A polynomial in matrices at several places belongs to the dual Weyl module if its evaluation
at one injective generic point transforms by the prescribed diagonal character under invertible
upper triangular matrices over Laurent polynomials. This criterion recognizes polynomial
numerators of semi-invariant regular functions on products of general linear groups, where
only invertible triangular matrices are available.

Diagonal scalings detect each column degree, and transvections detect the elementary column
invariances. The coefficient ring may have zero divisors. No assumption that its rational
points separate polynomials is needed.

The argument follows the one-place criterion in
`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UpperTriangular.Invertible`
and generalizes the multi-place degree and transvection proofs moved here from
`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UpperTriangular.Product`.
That module derives its converse from this criterion.
-/

public section

open MvPolynomial Matrix
open scoped LaurentPolynomial

namespace TauCeti.DualWeylModule

variable {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
  {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n : Φ → ℕ}
  {f : MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) R}

omit [Fintype Φ] in
private theorem multiColumnOperation_eq_C_of_laurent_transvection
    (Y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) S)
    (hY : Function.Injective (aeval (R := R) fun p : Σ τ, Fin (N τ) × Fin (n τ) =>
      Y p.1 p.2.1 p.2.2))
    (τ : Φ) (s t : Fin (n τ))
    (hf : aeval (fun p => ((Y p.1).map LaurentPolynomial.C *
        Function.update (fun τ' => (1 : Matrix (Fin (n τ')) (Fin (n τ')) S[T;T⁻¹])) τ
          (transvection s t (LaurentPolynomial.T 1 : S[T;T⁻¹])) p.1) p.2.1 p.2.2) f =
      LaurentPolynomial.C (aeval (fun p : Σ τ, Fin (N τ) × Fin (n τ) =>
        Y p.1 p.2.1 p.2.2) f)) :
    multiColumnOperation R τ s t f = Polynomial.C f := by
  -- Polynomial evaluation followed by the Laurent embedding remains injective.
  let Ψ : Polynomial (MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) R) →+* S[T;T⁻¹] :=
    (Polynomial.toLaurent (R := S)).comp
      (Polynomial.mapRingHom (aeval (R := R) fun p : Σ τ, Fin (N τ) × Fin (n τ) =>
        Y p.1 p.2.1 p.2.2).toRingHom)
  have hΨ : Function.Injective Ψ :=
    Polynomial.toLaurent_injective.comp (Polynomial.map_injective _ hY)
  have hcomp : Ψ.comp (multiColumnOperation (N := N) R τ s t).toRingHom =
      (aeval (R := R) fun p => ((Y p.1).map LaurentPolynomial.C *
        Function.update (fun τ' => (1 : Matrix (Fin (n τ')) (Fin (n τ')) S[T;T⁻¹])) τ
          (transvection s t (LaurentPolynomial.T 1 : S[T;T⁻¹])) p.1) p.2.1 p.2.2).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun p => ?_
    · simp [Ψ, Polynomial.algebraMap_apply]
    · obtain ⟨τ', a, i⟩ := p
      by_cases h : τ' = τ
      · subst τ'
        by_cases hi : i = t
        · subst i
          simp [Ψ, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
            mul_transvection_apply_same]
        · simp [Ψ, hi, Polynomial.toLaurent_C,
            mul_transvection_apply_of_ne s t a i hi]
      · simp [Ψ, h, Polynomial.toLaurent_C]
  apply hΨ
  have hC : Ψ (Polynomial.C f) =
      LaurentPolynomial.C (aeval (fun p : Σ τ, Fin (N τ) × Fin (n τ) =>
        Y p.1 p.2.1 p.2.2) f) := by
    simp [Ψ, Polynomial.toLaurent_C]
  rw [hC, ← hf]
  exact congr($hcomp f)

omit [DecidableEq Φ] in
private theorem columnDegrees_of_laurent_semiInvariant
    {d : ∀ τ, Fin (n τ) → ℕ}
    (Y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) S)
    (hY : Function.Injective (aeval (R := R) fun p : Σ τ, Fin (N τ) × Fin (n τ) =>
      Y p.1 p.2.1 p.2.2))
    (hf : ∀ B : ∀ τ, Matrix (Fin (n τ)) (Fin (n τ)) S[T;T⁻¹],
      (∀ τ, (B τ).IsUpperTriangular) → (∀ τ, IsUnit (B τ).det) →
      aeval (fun p => ((Y p.1).map LaurentPolynomial.C * B p.1) p.2.1 p.2.2) f =
        (∏ τ, ∏ i, B τ i i ^ d τ i) *
          LaurentPolynomial.C (aeval (fun p : Σ τ, Fin (N τ) × Fin (n τ) =>
            Y p.1 p.2.1 p.2.2) f))
    {m} (hm : m ∈ f.support) (τ : Φ) (t : Fin (n τ)) :
    ∑ a, m ⟨τ, (a, t)⟩ = d τ t := by
  classical
  -- Scale just column t at place τ by the Laurent variable.
  let w : (Σ τ, Fin (N τ) × Fin (n τ)) → ℤ :=
    fun p => if p.1 = τ ∧ HEq p.2.2 t then 1 else 0
  have hw : f.IsWeightedHomogeneous w (d τ t : ℤ) := by
    refine isWeightedHomogeneous_of_aeval_single_eq hY ?_
    let B : ∀ τ', Matrix (Fin (n τ')) (Fin (n τ')) S[T;T⁻¹] :=
      fun τ' => diagonal fun i =>
        if τ' = τ ∧ HEq i t then LaurentPolynomial.T 1 else 1
    have hdet : ∀ τ', IsUnit (B τ').det := by
      intro τ'
      rw [det_diagonal]
      apply IsUnit.prod_iff.mpr
      intro i _
      split_ifs
      · exact LaurentPolynomial.isUnit_T 1
      · exact isUnit_one
    have hleft : (fun p => AddMonoidAlgebra.single (w p) (Y p.1 p.2.1 p.2.2)) =
        fun p => ((Y p.1).map LaurentPolynomial.C * B p.1) p.2.1 p.2.2 := by
      funext p
      simp only [B, mul_diagonal, Matrix.map_apply]
      by_cases hp : p.1 = τ ∧ HEq p.2.2 t <;>
        simp [w, hp, LaurentPolynomial.single_eq_C_mul_T]
    have hchar : (∏ τ', ∏ i, B τ' i i ^ d τ' i) =
        LaurentPolynomial.T (d τ t : ℤ) := by
      rw [Finset.prod_eq_single τ]
      · simp [B, Finset.prod_ite_eq', ite_pow, LaurentPolynomial.T_pow]
      · intro τ' _ hτ'
        simp [B, hτ']
      · simp
    rw [hleft, hf B (fun _ => blockTriangular_diagonal _) hdet, hchar,
      LaurentPolynomial.single_eq_C_mul_T, mul_comm]
  have hwm : Finsupp.weight w m = ((∑ a, m ⟨τ, (a, t)⟩ : ℕ) : ℤ) := by
    let wNat : (Σ τ, Fin (N τ) × Fin (n τ)) → ℕ := fun p =>
      if (⟨p.1, p.2.2⟩ : Σ τ, Fin (n τ)) = ⟨τ, t⟩ then 1 else 0
    have hwcast : w = (Nat.castAddMonoidHom ℤ) ∘ wNat := by
      funext p
      simp [w, wNat]
    rw [hwcast, Finsupp.weight_comp, Finsupp.weight_ite_sigma_snd_eq_sum]
    simp only [Nat.coe_castAddMonoidHom]
  exact_mod_cast hwm.symm.trans (hw (mem_support_iff.mp hm))

/-- Invertible upper triangular matrices over Laurent polynomials detect membership in the
multi-place dual Weyl module. It suffices to test at one family of matrices whose joint
evaluation map on polynomials is injective. -/
theorem mem_multiDualWeylModule_of_forall_isUnit_det_aeval_mul
    {d : ∀ τ, Fin (n τ) → ℕ}
    (Y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) S)
    (hY : Function.Injective (aeval (R := R) fun p : Σ τ, Fin (N τ) × Fin (n τ) =>
      Y p.1 p.2.1 p.2.2))
    (hf : ∀ B : ∀ τ, Matrix (Fin (n τ)) (Fin (n τ)) S[T;T⁻¹],
      (∀ τ, (B τ).IsUpperTriangular) → (∀ τ, IsUnit (B τ).det) →
      aeval (fun p => ((Y p.1).map LaurentPolynomial.C * B p.1) p.2.1 p.2.2) f =
        (∏ τ, ∏ i, B τ i i ^ d τ i) *
          LaurentPolynomial.C (aeval (fun p : Σ τ, Fin (N τ) × Fin (n τ) =>
            Y p.1 p.2.1 p.2.2) f)) :
    f ∈ multiDualWeylModule R N d := by
  classical
  rw [mem_multiDualWeylModule]
  refine ⟨fun _ hm => columnDegrees_of_laurent_semiInvariant Y hY hf hm,
    fun τ s t hst => ?_⟩
  let B : ∀ τ', Matrix (Fin (n τ')) (Fin (n τ')) S[T;T⁻¹] :=
    Function.update (fun τ' => (1 : Matrix (Fin (n τ')) (Fin (n τ')) S[T;T⁻¹])) τ
      (transvection s t (LaurentPolynomial.T 1))
  have hB : ∀ τ', (B τ').IsUpperTriangular := by
    intro τ'
    by_cases h : τ' = τ
    · subst τ'
      simpa [B] using blockTriangular_transvection (c := (LaurentPolynomial.T 1)) hst.le
    · simp [B, h, blockTriangular_one]
  have hdet : ∀ τ', IsUnit (B τ').det := by
    intro τ'
    by_cases h : τ' = τ
    · subst τ'
      simp [B, det_transvection_of_ne s t hst.ne]
    · simp [B, h]
  have hchar : (∏ τ', ∏ i, B τ' i i ^ d τ' i) = 1 := by
    apply Finset.prod_eq_one
    intro τ' _
    by_cases h : τ' = τ
    · subst τ'
      apply Finset.prod_eq_one
      intro i _
      have hi : ¬ (s = i ∧ t = i) := fun hi => hst.ne (hi.1.trans hi.2.symm)
      simp [B, transvection, hi]
    · simp [B, h]
  apply multiColumnOperation_eq_C_of_laurent_transvection Y hY τ s t
  simpa only [hchar, one_mul] using hf B hB hdet

end TauCeti.DualWeylModule
