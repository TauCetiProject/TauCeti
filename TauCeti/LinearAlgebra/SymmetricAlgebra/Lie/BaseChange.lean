/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
public import TauCeti.RingTheory.Derivation.BaseChange
import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Invariant polynomial functions under extension of scalars

Let `M` be a finite projective module over a commutative ring `R`, and `A` a commutative
`R`-algebra. Polynomial functions on `A ⊗[R] M` are the extension of scalars of polynomial functions
on `M`: this file constructs the isomorphism

`SymmetricAlgebra.dualBaseChangeEquiv : A ⊗[R] S(M*) ≃ₐ[A] S((A ⊗[R] M)*)`

and shows that, at a point `1 ⊗ x`, the image of `a ⊗ p` takes the value `a * p x`
(`SymmetricAlgebra.lift_eval_dualBaseChangeEquiv_tmul`). When `M` is a module over a Lie algebra
`L`, the isomorphism intertwines the extension of scalars of the action of `y : L` with the action
of `1 ⊗ y` (`TauCeti.SymmetricAlgebra.lieModuleDerivation_dualBaseChangeEquiv`).

Consequently an invariant polynomial function `p` on `A ⊗[R] M` can be pushed down to `M` along any
`R`-linear form `c : A → R`: there is an invariant polynomial function on `M` with values
`c (p (1 ⊗ x))` (`TauCeti.SymmetricAlgebra.exists_mem_lieInvariants_lift_eval_eq`). If `c 1 = 1`,
for example for a retraction of a field extension, this descends statements about the existence of
invariant functions with prescribed values from an algebraically closed field to the ground field.

## Main definitions

* `SymmetricAlgebra.dualBaseChangeEquiv`.

## Main results

* `SymmetricAlgebra.lift_eval_dualBaseChangeEquiv_tmul`: its evaluation at the points of `M`.
* `TauCeti.SymmetricAlgebra.lieModuleDerivation_dualBaseChangeEquiv`: its equivariance.
* `TauCeti.SymmetricAlgebra.exists_mem_lieInvariants_lift_eval_eq`: descent of invariants along a
  linear form.
-/

public section

open TensorProduct Module TauCeti.Module.Dual TauCeti.SymmetricAlgebra

variable {R L M : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]

namespace SymmetricAlgebra

variable (R M) in
/-- **Polynomial functions commute with extension of scalars.** For a finite projective module `M`,
the algebra isomorphism from `A ⊗[R] S(M*)` to the polynomial functions on `A ⊗[R] M` that sends
`a ⊗ φ`, for a linear form `φ` on `M`, to `a` times the extension of `φ`. -/
noncomputable def dualBaseChangeEquiv :
    A ⊗[R] SymmetricAlgebra R (Dual R M) ≃ₐ[A] SymmetricAlgebra A (Dual A (A ⊗[R] M)) :=
  (scalarTensorBialgEquiv (k := R) (K := A) (M := Dual R M)).toAlgEquiv.trans
    (mapEquiv A baseChangeEvaluationEquiv)

/-- On a pure tensor of a linear form, `dualBaseChangeEquiv` is the extension of that linear
form. -/
@[simp]
theorem dualBaseChangeEquiv_tmul_ι (a : A) (φ : Dual R M) :
    dualBaseChangeEquiv R M A (a ⊗ₜ[R] ι R (Dual R M) φ) =
      a • ι A (Dual A (A ⊗[R] M)) (Dual.baseChange A φ) := by
  rw [dualBaseChangeEquiv, AlgEquiv.trans_apply, BialgEquiv.coe_toAlgEquiv,
    scalarTensorBialgEquiv_tmul_ι, mapEquiv_ι, baseChangeEvaluationEquiv_apply,
    Module.Dual.baseChangeEvaluation_tmul_eq_smul, map_smul]

/-- The inverse of `dualBaseChangeEquiv` sends the extension of a linear form `φ` to `1 ⊗ φ`. -/
@[simp]
theorem dualBaseChangeEquiv_symm_ι_baseChange (φ : Dual R M) :
    (dualBaseChangeEquiv R M A).symm (ι A (Dual A (A ⊗[R] M)) (Dual.baseChange A φ)) =
      1 ⊗ₜ[R] ι R (Dual R M) φ := by
  rw [AlgEquiv.symm_apply_eq, dualBaseChangeEquiv_tmul_ι, one_smul]

/-- **Values of an extended polynomial function**: at the point `1 ⊗ x`, the polynomial function
corresponding to `a ⊗ p` takes the value `a * p x`. -/
@[simp]
theorem lift_eval_dualBaseChangeEquiv_tmul (a : A) (p : SymmetricAlgebra R (Dual R M)) (x : M) :
    lift (Dual.eval A (A ⊗[R] M) (1 ⊗ₜ[R] x)) (dualBaseChangeEquiv R M A (a ⊗ₜ[R] p)) =
      a * algebraMap R A (lift (Dual.eval R M x) p) := by
  have h (p : SymmetricAlgebra R (Dual R M)) : lift (Dual.eval A (A ⊗[R] M) (1 ⊗ₜ[R] x))
      (dualBaseChangeEquiv R M A (1 ⊗ₜ[R] p)) = algebraMap R A (lift (Dual.eval R M x) p) := by
    induction p using SymmetricAlgebra.induction with
    | algebraMap r =>
      rw [← Algebra.TensorProduct.algebraMap_apply', IsScalarTower.algebraMap_apply R A,
        AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply,
        Algebra.algebraMap_self_apply]
    | ι φ => simp [Algebra.smul_def]
    | mul p q hp hq =>
      have hpq := Algebra.TensorProduct.tmul_mul_tmul (R := R) (1 : A) 1 p q
      rw [one_mul] at hpq
      rw [← hpq, map_mul, map_mul, hp, hq, map_mul, map_mul]
    | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
  rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul, h, smul_eq_mul, smul_eq_mul,
    mul_one]

end SymmetricAlgebra

namespace TauCeti.SymmetricAlgebra

open _root_.SymmetricAlgebra

variable [LieRing L] [LieAlgebra R L] [LieRingModule L M] [LieModule R L M]

/-- **Equivariance**: the isomorphism `SymmetricAlgebra.dualBaseChangeEquiv` intertwines the
extension of scalars of the action of `y : L` on `S(M*)` with the action of `1 ⊗ y`. -/
theorem lieModuleDerivation_dualBaseChangeEquiv (y : L)
    (z : A ⊗[R] _root_.SymmetricAlgebra R (Dual R M)) :
    lieModuleDerivation A (A ⊗[R] L) (Dual A (A ⊗[R] M)) (1 ⊗ₜ[R] y)
        (dualBaseChangeEquiv R M A z) =
      dualBaseChangeEquiv R M A ((lieModuleDerivation R L (Dual R M) y).baseChange A z) := by
  have hφ (φ : Dual R M) : ⁅(1 : A) ⊗ₜ[R] y, Dual.baseChange A φ⁆ = Dual.baseChange A ⁅y, φ⁆ := by
    ext x
    simp
  have h (p : _root_.SymmetricAlgebra R (Dual R M)) :
      lieModuleDerivation A (A ⊗[R] L) (Dual A (A ⊗[R] M)) (1 ⊗ₜ[R] y)
          (dualBaseChangeEquiv R M A (1 ⊗ₜ[R] p)) =
        dualBaseChangeEquiv R M A (1 ⊗ₜ[R] lieModuleDerivation R L (Dual R M) y p) := by
    induction p using _root_.SymmetricAlgebra.induction with
    | algebraMap r =>
      rw [← Algebra.TensorProduct.algebraMap_apply', IsScalarTower.algebraMap_apply R A,
        AlgEquiv.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap, tmul_zero,
        map_zero]
    | ι φ => simp [hφ]
    | mul p q hp hq =>
      have hmul (p q : _root_.SymmetricAlgebra R (Dual R M)) :
          (1 : A) ⊗ₜ[R] (p * q) = (1 ⊗ₜ[R] p) * (1 ⊗ₜ[R] q) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp only [Derivation.leibniz, smul_eq_mul, tmul_add, hmul, map_add, map_mul, hp, hq]
    | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
  induction z using TensorProduct.inductionOn with
  | tmul a p =>
    rw [Derivation.baseChange_tmul, ← mul_one a, ← smul_eq_mul, ← smul_tmul', ← smul_tmul',
      map_smul, Derivation.map_smul, h, map_smul]
  | add z w hz hw => simp only [map_add, hz, hw]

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
