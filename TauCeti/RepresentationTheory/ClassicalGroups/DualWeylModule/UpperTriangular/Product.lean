/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UpperTriangular.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UpperTriangular.MultiInvertible
import Mathlib.RingTheory.MvPolynomial.Tower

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

/-- The upper triangular semi-invariance identity detects all multi-place column degrees
and elementary column invariances. Algebras in the maximum of the coefficient and place
universes suffice. -/
theorem mem_multiDualWeylModule_of_forall_aeval_mul_of_isUpperTriangular :
    f ∈ multiDualWeylModule R N d := by
  let Y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ))
      (MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) R) :=
    fun τ a i => X ⟨τ, (a, i)⟩
  apply mem_multiDualWeylModule_of_forall_isUnit_det_aeval_mul Y
    (by simpa only [Y, Prod.mk.eta, Sigma.eta, aeval_X_left, AlgHom.coe_id] using
      Function.injective_id)
  intro B hB _
  have hC : aeval (R := R) (fun p => LaurentPolynomial.C (X p)) f =
      LaurentPolynomial.C f := by
    simpa only [Function.comp_def, ← LaurentPolynomial.C_eq_algebraMap,
      aeval_X_left_apply] using
      MvPolynomial.aeval_algebraMap_apply
        (LaurentPolynomial (MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) R)) (X (R := R)) f
  have hEval : (fun p : Σ τ, Fin (N τ) × Fin (n τ) =>
      (Y p.1).map LaurentPolynomial.C p.2.1 p.2.2) =
      fun p => LaurentPolynomial.C (X p) := by
    funext ⟨τ, a, i⟩
    exact Matrix.map_apply
  have h := hf _ (fun τ => (Y τ).map LaurentPolynomial.C) B hB
  rw [hEval, hC] at h
  simpa only [Y, Prod.mk.eta, Sigma.eta, aeval_X_left_apply] using h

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
