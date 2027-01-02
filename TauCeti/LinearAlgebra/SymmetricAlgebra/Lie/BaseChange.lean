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
# Invariants of a Lie algebra in a symmetric algebra under extension of scalars

Let `M` be a module over a Lie algebra `L` over a commutative ring `R`, and `A` a commutative
`R`-algebra. The isomorphism `SymmetricAlgebra.scalarTensorBialgEquiv` of `A ⊗[R] S(M)` with
`S(A ⊗[R] M)` intertwines the extension of scalars of the action of `L` with the action of
`A ⊗[R] L` (`TauCeti.SymmetricAlgebra.lieModuleDerivation_scalarTensorBialgEquiv`), so it sends
`1 ⊗ p` to an invariant if `p` is invariant
(`TauCeti.SymmetricAlgebra.scalarTensorBialgEquiv_tmul_mem_lieInvariants`).

## Polynomial functions

Suppose now that `M` is finite and projective over `R`. Polynomial functions on `A ⊗[R] M` are the
extension of scalars of polynomial functions on `M`, by the isomorphism
`SymmetricAlgebra.dualBaseChangeEquiv`. This isomorphism intertwines the extension of scalars of the
action of `y : L` with the action of `1 ⊗ y`
(`TauCeti.SymmetricAlgebra.lieModuleDerivation_dualBaseChangeEquiv`).

Consequently an invariant polynomial function `p` on `A ⊗[R] M` can be pushed down to `M` along any
`R`-linear form `c : A → R`: there is an invariant polynomial function on `M` with values
`c (p (1 ⊗ x))` (`TauCeti.SymmetricAlgebra.exists_mem_lieInvariants_lift_eval_eq`). If `c 1 = 1`,
for example for a retraction of a field extension, this descends statements about the existence of
invariant functions with prescribed values from an algebraically closed field to the ground field.

## Main results

* `TauCeti.SymmetricAlgebra.lieModuleDerivation_scalarTensorBialgEquiv`: equivariance of
  `SymmetricAlgebra.scalarTensorBialgEquiv`.
* `TauCeti.SymmetricAlgebra.scalarTensorBialgEquiv_tmul_mem_lieInvariants`: the extension of scalars
  of an invariant is invariant.
* `TauCeti.SymmetricAlgebra.lieModuleDerivation_dualBaseChangeEquiv`: equivariance of
  `SymmetricAlgebra.dualBaseChangeEquiv`.
* `TauCeti.SymmetricAlgebra.exists_mem_lieInvariants_lift_eval_eq`: descent of invariants along a
  linear form.
-/

public section

open TensorProduct Module TauCeti.Module.Dual TauCeti.SymmetricAlgebra

variable {R L M : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

namespace TauCeti.SymmetricAlgebra

open _root_.SymmetricAlgebra

variable [LieRing L] [LieAlgebra R L] [LieRingModule L M] [LieModule R L M]

/-- **Equivariance**: the isomorphism `A ⊗ S(M) ≃ S(A ⊗ M)` intertwines the action of `a ⊗ y` on
`S(A ⊗ M)` with `a` times the extension of scalars of the action of `y : L` on `S(M)`. -/
@[simp]
theorem lieModuleDerivation_scalarTensorBialgEquiv (a : A) (y : L)
    (z : A ⊗[R] _root_.SymmetricAlgebra R M) :
    lieModuleDerivation A (A ⊗[R] L) (A ⊗[R] M) (a ⊗ₜ[R] y)
        (scalarTensorBialgEquiv (k := R) (K := A) z) =
      a • scalarTensorBialgEquiv (k := R) (K := A)
        ((lieModuleDerivation R L M y).baseChange A z) := by
  let e : A ⊗[R] _root_.SymmetricAlgebra R M ≃ₐ[A] _root_.SymmetricAlgebra A (A ⊗[R] M) :=
    (scalarTensorBialgEquiv (k := R) (K := A)).toAlgEquiv
  have he (z) : scalarTensorBialgEquiv (k := R) (K := A) z = e z := by simp [e]
  have hι (b : A) (m : M) : e (b ⊗ₜ ι R M m) = ι A (A ⊗[R] M) (b ⊗ₜ m) := by
    rw [← he, scalarTensorBialgEquiv_tmul_ι]
  have h : lieModuleDerivation A (A ⊗[R] L) (A ⊗[R] M) (a ⊗ₜ[R] y) =
      a • ((lieModuleDerivation R L M y).baseChange A).conjAlgEquiv e := by
    refine derivation_ext fun m ↦ ?_
    induction m using TensorProduct.inductionOn with
    | tmul b m =>
      rw [smul_apply, Derivation.conjAlgEquiv_apply, ← hι, AlgEquiv.symm_apply_apply, hι]
      simp [hι, ← map_smul, TensorProduct.smul_tmul']
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [he, he, h, smul_apply, Derivation.conjAlgEquiv_apply, AlgEquiv.symm_apply_apply]

/-- **The extension of scalars of an invariant is invariant**: if `p : S(M)` is invariant under `L`,
then `a ⊗ p`, read in `S(A ⊗ M)`, is invariant under `A ⊗ L`. -/
theorem scalarTensorBialgEquiv_tmul_mem_lieInvariants (a : A) {p : _root_.SymmetricAlgebra R M}
    (hp : p ∈ lieInvariants R L M) :
    scalarTensorBialgEquiv (k := R) (K := A) (a ⊗ₜ[R] p) ∈
      lieInvariants A (A ⊗[R] L) (A ⊗[R] M) := by
  refine mem_lieInvariants.2 fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul b y =>
    rw [lieModuleDerivation_scalarTensorBialgEquiv, Derivation.baseChange_tmul,
      mem_lieInvariants.1 hp y, TensorProduct.tmul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [map_add, add_apply, hx, hy, add_zero]

variable [Module.Finite R M] [Module.Projective R M]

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
