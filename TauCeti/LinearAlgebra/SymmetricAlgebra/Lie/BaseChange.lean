/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BaseChange
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
public import TauCeti.RingTheory.Derivation.BaseChange
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.RingTheory.Derivation.Basic

/-!
# Invariant polynomial functions under extension of scalars

Let `M` be a finite projective module over a commutative ring `R`, and `A` a commutative
`R`-algebra. Polynomial functions on `A ⊗[R] M` are the extension of scalars of polynomial functions
on `M`, by the isomorphism `SymmetricAlgebra.dualBaseChangeEquiv`. When `M` is a module over a Lie
algebra `L`, this isomorphism intertwines the extension of scalars of the action of `y : L` with the
action of `1 ⊗ y` (`TauCeti.SymmetricAlgebra.lieModuleDerivation_dualBaseChangeEquiv`).

Consequently an invariant polynomial function `p` on `A ⊗[R] M` can be pushed down to `M` along any
`R`-linear form `c : A → R`: there is an invariant polynomial function on `M` with values
`c (p (1 ⊗ x))` (`TauCeti.SymmetricAlgebra.exists_mem_lieInvariants_lift_eval_eq`). If `c 1 = 1`,
for example for a retraction of a field extension, this descends statements about the existence of
invariant functions with prescribed values from an algebraically closed field to the ground field.

For an arbitrary Lie module `M`, the canonical isomorphism `A ⊗[R] S(M) ≃ S(A ⊗[R] M)` is likewise
equivariant (`TauCeti.SymmetricAlgebra.lieModuleDerivation_scalarTensorBialgEquiv_tmul`).

## Main results

* `TauCeti.SymmetricAlgebra.lieModuleDerivation_scalarTensorBialgEquiv_tmul`: equivariance of
  `A ⊗[R] S(M) ≃ S(A ⊗[R] M)`.
* `TauCeti.SymmetricAlgebra.lieModuleDerivation_dualBaseChangeEquiv`: equivariance of
  `SymmetricAlgebra.dualBaseChangeEquiv`.
* `TauCeti.SymmetricAlgebra.exists_mem_lieInvariants_lift_eval_eq`: descent of invariants along a
  linear form.
-/

public section

open TensorProduct Module TauCeti.Module.Dual TauCeti.SymmetricAlgebra

namespace TauCeti.SymmetricAlgebra

variable {k L M : Type*} (A : Type*) [CommRing k] [CommRing A] [Algebra k A] [LieRing L]
  [LieAlgebra k L] [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]

/-- The canonical isomorphism `A ⊗ S(M) ≃ S(A ⊗ M)` intertwines the action of `y : L` on `S(M)`,
extended to `A ⊗ S(M)` and multiplied by `a`, with the action of `a ⊗ y`. -/
@[simp]
theorem lieModuleDerivation_scalarTensorBialgEquiv_tmul (a b : A) (y : L)
    (p : SymmetricAlgebra k M) :
    lieModuleDerivation A (A ⊗[k] L) (A ⊗[k] M) (a ⊗ₜ y)
        (SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := A) (b ⊗ₜ p)) =
      SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := A)
        ((a * b) ⊗ₜ lieModuleDerivation k L M y p) := by
  -- The case `b = 1`, to which the general one reduces by `A`-linearity.
  have h1 : lieModuleDerivation A (A ⊗[k] L) (A ⊗[k] M) (a ⊗ₜ y)
        (SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := A) (1 ⊗ₜ p)) =
      SymmetricAlgebra.scalarTensorBialgEquiv (k := k) (K := A)
        (a ⊗ₜ lieModuleDerivation k L M y p) := by
    induction p using SymmetricAlgebra.induction with
    | algebraMap c =>
      have h : (1 : A) ⊗ₜ[k] algebraMap k (SymmetricAlgebra k M) c =
          algebraMap A _ (algebraMap k A c) := by
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
          ← Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.algebraMap_apply,
          Algebra.algebraMap_self_apply]
      simp [h]
    | ι x => simp
    | mul p q hp hq =>
      have h : (1 : A) ⊗ₜ[k] (p * q) = (1 ⊗ₜ p) * (1 ⊗ₜ q) := by simp
      rw [h, map_mul, Derivation.leibniz, hp, hq, Derivation.leibniz, TensorProduct.tmul_add,
        map_add]
      simp only [smul_eq_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
  have hb : b ⊗ₜ[k] p = b • (1 : A) ⊗ₜ[k] p := by simp [TensorProduct.smul_tmul']
  have hab : (a * b) ⊗ₜ[k] lieModuleDerivation k L M y p =
      b • a ⊗ₜ[k] lieModuleDerivation k L M y p := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
  rw [hb, hab, map_smul, Derivation.map_smul, h1, map_smul]

end TauCeti.SymmetricAlgebra

variable {R L M : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]

namespace TauCeti.SymmetricAlgebra

open _root_.SymmetricAlgebra

variable [LieRing L] [LieAlgebra R L] [LieRingModule L M] [LieModule R L M]

/-- **Equivariance**: the isomorphism `SymmetricAlgebra.dualBaseChangeEquiv` intertwines the
extension of scalars of the action of `y : L` on `S(M*)` with the action of `1 ⊗ y`. -/
@[simp]
theorem lieModuleDerivation_dualBaseChangeEquiv (y : L)
    (z : A ⊗[R] _root_.SymmetricAlgebra R (Dual R M)) :
    lieModuleDerivation A (A ⊗[R] L) (Dual A (A ⊗[R] M)) (1 ⊗ₜ[R] y)
        (dualBaseChangeEquiv R M A z) =
      dualBaseChangeEquiv R M A ((lieModuleDerivation R L (Dual R M) y).baseChange A z) := by
  have h : lieModuleDerivation A (A ⊗[R] L) (Dual A (A ⊗[R] M)) (1 ⊗ₜ[R] y) =
      ((lieModuleDerivation R L (Dual R M) y).baseChange A).conjAlgEquiv
        (dualBaseChangeEquiv R M A) := by
    refine derivation_ext fun ψ ↦ ?_
    obtain ⟨t, rfl⟩ := (baseChangeEvaluationEquiv (R := R) (A := A) (M := M)).surjective ψ
    induction t using TensorProduct.inductionOn with
    | tmul a φ =>
      have hφ : ⁅(1 : A) ⊗ₜ[R] y, Dual.baseChange A φ⁆ = Dual.baseChange A ⁅y, φ⁆ := by
        ext x
        simp
      simp [Dual.baseChangeEvaluation_tmul_eq_smul, hφ]
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [h, Derivation.conjAlgEquiv_apply, AlgEquiv.symm_apply_apply]

/-- **Descent of invariants along a linear form.** Let `c : A → R` be `R`-linear. For every
polynomial function `p` on `A ⊗[R] M` invariant under `A ⊗[R] L`, the function `x ↦ c (p (1 ⊗ x))`
on `M` is given by a polynomial function invariant under `L`. -/
theorem exists_mem_lieInvariants_lift_eval_eq (c : A →ₗ[R] R)
    {p : _root_.SymmetricAlgebra A (Dual A (A ⊗[R] M))}
    (hp : p ∈ lieInvariants A (A ⊗[R] L) (Dual A (A ⊗[R] M))) :
    ∃ q ∈ lieInvariants R L (Dual R M), ∀ x : M,
      lift (Dual.eval R M x) q = c (lift (Dual.eval A (A ⊗[R] M) (1 ⊗ₜ[R] x)) p) := by
  let Λ : A ⊗[R] _root_.SymmetricAlgebra R (Dual R M) →ₗ[R] _root_.SymmetricAlgebra R (Dual R M) :=
    (TensorProduct.lid R _).toLinearMap ∘ₗ c.rTensor _
  obtain ⟨z, rfl⟩ := (dualBaseChangeEquiv R M A).surjective p
  refine ⟨Λ z, mem_lieInvariants.2 fun y ↦ ?_, fun x ↦ ?_⟩
  · have h (z) : lieModuleDerivation R L (Dual R M) y (Λ z) =
        Λ ((lieModuleDerivation R L (Dual R M) y).baseChange A z) := by
      induction z using TensorProduct.inductionOn with
      | tmul a s => simp [Λ]
      | add z w hz hw => simp only [map_add, hz, hw]
    have hz := mem_lieInvariants.1 hp (1 ⊗ₜ[R] y)
    rw [lieModuleDerivation_dualBaseChangeEquiv, EmbeddingLike.map_eq_zero_iff] at hz
    rw [h, hz, map_zero]
  · clear hp
    induction z using TensorProduct.inductionOn with
    | tmul a s =>
      rw [lift_eval_dualBaseChangeEquiv_tmul, mul_comm a, ← Algebra.smul_def]
      simp [Λ, mul_comm]
    | add z w hz hw => simp only [map_add, hz, hw]

end TauCeti.SymmetricAlgebra
