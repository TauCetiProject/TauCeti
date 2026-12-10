/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UpperTriangular.Basic
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Upper triangular semi-invariants at several places

The multi-place polynomial dual Weyl module is the space of semi-invariants for a product
of upper triangular matrix monoids. The character is the product of the diagonal characters
at the individual places. The identity is tested over commutative algebras, so it is a
polynomial identity even when the coefficient ring is finite or has zero divisors.

The forward implication uses the product bideterminant basis and the one-place
semi-invariance theorem. Conversely, generic diagonal scalings detect column degrees and
generic transvections detect the elementary column invariance conditions.

## References

The polynomial semi-invariant model follows grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
`src/Lib/GLn/SchurModule/Basic.lean`. The one-place characterization and the product basis
are provided by the imported modules.
-/

public section

open MvPolynomial Matrix

universe u v w

namespace TauCeti.DualWeylModule

variable {R : Type u} [CommRing R] {Φ : Type w} [Fintype Φ] [DecidableEq Φ]
  {N n : Φ → ℕ}

/-- A multi-place dual Weyl polynomial transforms by the product diagonal character under
right multiplication by a family of upper triangular matrices, over any commutative algebra. -/
theorem aeval_mul_of_mem_multiDualWeylModule
    {S : Type v} [CommRing S] [Algebra R S]
    {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {f : MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) R}
    (hf : f ∈ multiDualWeylModule R N (fun τ s => (μ τ).rowLen s))
    (Y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) S)
    {B : ∀ τ, Matrix (Fin (n τ)) (Fin (n τ)) S}
    (hB : ∀ τ, (B τ).IsUpperTriangular) :
    aeval (fun p => (Y p.1 * B p.1) p.2.1 p.2.2) f =
      (∏ τ, ∏ i, B τ i i ^ (μ τ).rowLen i) *
        aeval (fun p => Y p.1 p.2.1 p.2.2) f := by
  have hspan := multiDualWeylModule_le_span_prod_rename_bideterminant_ssytFilling
    (R := R) N n μ hμ hf
  clear hf
  induction hspan using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, rfl⟩ := hg
    simp only [map_prod, aeval_rename]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro τ _
    simpa only [Function.comp_def] using aeval_mul_of_isUpperTriangular
      (R := R) (N := N τ) (n := n τ)
      (bideterminant_mem_dualWeylModule R (μ τ) (hμ τ) (ssytFilling (T τ))) (Y τ) (hB τ)
  | zero => simp
  | add f g _ _ hf hg => simp [hf, hg, mul_add]
  | smul r f _ hf => simp [hf, Algebra.smul_def, mul_left_comm]

section Converse

variable
    {d : ∀ τ, Fin (n τ) → ℕ}
    {f : MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) R}
    (hf : ∀ (S : Type (max u w)) [CommRing S] [Algebra R S]
      (Y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) S)
      (B : ∀ τ, Matrix (Fin (n τ)) (Fin (n τ)) S),
      (∀ τ, (B τ).IsUpperTriangular) →
      aeval (fun p => (Y p.1 * B p.1) p.2.1 p.2.2) f =
        (∏ τ, ∏ i, B τ i i ^ d τ i) * aeval (fun p => Y p.1 p.2.1 p.2.2) f)

include hf

omit [DecidableEq Φ] in
private theorem columnDegrees_of_forall_aeval_mul_of_isUpperTriangular
    {m} (hm : m ∈ f.support) (τ : Φ) (t : Fin (n τ)) :
    ∑ a : Fin (N τ), m ⟨τ, (a, t)⟩ = d τ t := by
  classical
  let A := Polynomial (MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) R)
  let Y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) A :=
    fun τ a i => Polynomial.C (X ⟨τ, (a, i)⟩)
  have hC : aeval (fun p => Y p.1 p.2.1 p.2.2) f = Polynomial.C f := by
    simpa only [aeval_X_left_apply, Polynomial.CAlgHom_apply] using
      (comp_aeval_apply (f := X) (Polynomial.CAlgHom (R := R)
        (A := MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) R)) f).symm
  let w : (Σ τ, Fin (N τ) × Fin (n τ)) → ℕ :=
    fun p => if p.1 = τ ∧ HEq p.2.2 t then 1 else 0
  let B : ∀ τ', Matrix (Fin (n τ')) (Fin (n τ')) A :=
    fun τ' => diagonal fun i => if τ' = τ ∧ HEq i t then Polynomial.X else 1
  have h := hf A Y B (fun _ => blockTriangular_diagonal _)
  have hchar : (∏ τ', ∏ i, B τ' i i ^ d τ' i) = Polynomial.X ^ d τ t := by
    rw [Finset.prod_eq_single τ]
    · simp [B, Finset.prod_ite_eq']
    · intro τ' _ hτ'
      simp [B, hτ']
    · simp
  rw [hchar, hC] at h
  rw [mul_comm (Polynomial.X ^ d τ t)] at h
  have hY : (fun p => (Y p.1 * B p.1) p.2.1 p.2.2) =
      fun p => Polynomial.C (X p) * Polynomial.X ^ w p := by
    funext p
    dsimp only [B]
    rw [mul_diagonal]
    simp only [Y, w, pow_ite, pow_one, pow_zero]
  rw [hY] at h
  have hw := isWeightedHomogeneous_of_aeval_C_X_mul_X_pow_eq h
  have hd := hw (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply] at hd
  rw [Finsupp.sum_fintype m (fun i c => c • w i) (fun _ => zero_smul _ _)] at hd
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type] at hd
  have hw : (∑ τ', ∑ a : Fin (N τ'), ∑ i : Fin (n τ'),
      m ⟨τ', (a, i)⟩ • w ⟨τ', (a, i)⟩) = ∑ a, m ⟨τ, (a, t)⟩ := by
    rw [Finset.sum_eq_single τ]
    · simp [w, Finset.sum_ite_eq']
    · intro τ' _ hτ'
      simp [w, hτ']
    · simp
  rwa [hw] at hd

private theorem multiColumnOperation_eq_C_of_forall_aeval_mul_of_isUpperTriangular
    (τ : Φ) (s t : Fin (n τ)) (hst : s < t) :
    multiColumnOperation (N := N) R τ s t f = Polynomial.C f := by
  classical
  let A := Polynomial (MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) R)
  let Y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) A :=
    fun τ a i => Polynomial.C (X ⟨τ, (a, i)⟩)
  have hC : aeval (fun p => Y p.1 p.2.1 p.2.2) f = Polynomial.C f := by
    simpa only [aeval_X_left_apply, Polynomial.CAlgHom_apply] using
      (comp_aeval_apply (f := X) (Polynomial.CAlgHom (R := R)
        (A := MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) R)) f).symm
  let B : ∀ τ', Matrix (Fin (n τ')) (Fin (n τ')) A :=
    Function.update (fun _ => 1) τ (transvection s t Polynomial.X)
  have hB : ∀ τ', (B τ').IsUpperTriangular := by
    intro τ'
    by_cases h : τ' = τ
    · subst τ'
      simpa [B] using blockTriangular_transvection (c := (Polynomial.X : A)) hst.le
    · simp [B, h, blockTriangular_one]
  have h := hf A Y B hB
  have hchar : (∏ τ', ∏ i, B τ' i i ^ d τ' i) = 1 := by
    apply Finset.prod_eq_one
    intro τ' _
    by_cases h : τ' = τ
    · subst τ'
      apply Finset.prod_eq_one
      intro i _
      have hne : ¬ (s = i ∧ t = i) := by omega
      simp [B, transvection, hne]
    · simp [B, h]
  rw [hchar, one_mul, hC] at h
  have heval : aeval (fun p => (Y p.1 * B p.1) p.2.1 p.2.2) =
      multiColumnOperation (N := N) R τ s t := by
    apply MvPolynomial.algHom_ext
    rintro ⟨τ', a, i⟩
    by_cases h : τ' = τ
    · subst τ'
      by_cases hi : i = t
      · subst i
        simp only [B, Function.update_self, aeval_X,
          multiColumnOperation_X, dite_true, ite_true]
        exact mul_transvection_apply_same s t a Polynomial.X (Y τ)
      · simp only [B, Function.update_self, aeval_X, multiColumnOperation_X,
          dite_true, hi, ite_false, add_zero]
        exact mul_transvection_apply_of_ne s t a i hi Polynomial.X (Y τ)
    · simp only [B, Function.update_of_ne h, aeval_X,
        multiColumnOperation_X, h, dite_false, add_zero]
      exact congrFun (congrFun (Matrix.mul_one (Y τ')) a) i
  rwa [heval] at h

/-- The upper triangular semi-invariance identity detects all multi-place column degrees
and elementary column invariances. Algebras in the maximum of the coefficient and place
universes suffice. -/
theorem mem_multiDualWeylModule_of_forall_aeval_mul_of_isUpperTriangular :
    f ∈ multiDualWeylModule R N d := by
  rw [mem_multiDualWeylModule]
  exact ⟨fun _ hm => columnDegrees_of_forall_aeval_mul_of_isUpperTriangular hf hm,
    multiColumnOperation_eq_C_of_forall_aeval_mul_of_isUpperTriangular hf⟩

end Converse

/-- The multi-place dual Weyl module of a family of shapes is exactly the space of
upper triangular semi-invariants with the product diagonal character. -/
theorem mem_multiDualWeylModule_iff_forall_aeval_mul_of_isUpperTriangular
    {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {f : MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) R} :
    f ∈ multiDualWeylModule R N (fun τ s => (μ τ).rowLen s) ↔
      ∀ (S : Type (max u w)) [CommRing S] [Algebra R S]
        (Y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) S)
        (B : ∀ τ, Matrix (Fin (n τ)) (Fin (n τ)) S),
        (∀ τ, (B τ).IsUpperTriangular) →
        aeval (fun p => (Y p.1 * B p.1) p.2.1 p.2.2) f =
          (∏ τ, ∏ i, B τ i i ^ (μ τ).rowLen i) *
            aeval (fun p => Y p.1 p.2.1 p.2.2) f :=
  ⟨fun hf _ _ _ Y _ hB => aeval_mul_of_mem_multiDualWeylModule hμ hf Y hB,
    mem_multiDualWeylModule_of_forall_aeval_mul_of_isUpperTriangular⟩

end TauCeti.DualWeylModule
