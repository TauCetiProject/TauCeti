/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.Compatibility

import Mathlib.Algebra.Azumaya.Defs
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The adjoint action of a Hopf algebra

Let `K` be a Hopf algebra with antipode `S` and `f : K → A` a homomorphism of algebras. The
**adjoint action** `k · a = f(k₁) a f(S k₂)` makes `A` a left `K`-module algebra. For a group
algebra it is conjugation by the units `f(g)`. The pair `(id, f)` satisfies the covariance relation
`f(k) a = (k₁ · a) f(k₂)` of the smash product `A # K`.

## Main definitions and results

* `TauCeti.LeftModuleAlgebra.adjoint`: the adjoint action along `f`.
* `TauCeti.LeftModuleAlgebra.adjoint_action_eq_sum`: its formula in any representation of the
  coproduct.
* `TauCeti.LeftModuleAlgebra.smashCompatible_adjoint`: the covariance relation.

## References

* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS 82, §3.4.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra HopfAlgebra

namespace TauCeti.LeftModuleAlgebra

variable {R K A B : Type*} [CommSemiring R] [Semiring K] [HopfAlgebra R K]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- The algebra map `k ↦ (a ↦ f(k₁) a f(S k₂))` underlying `adjoint`. -/
private noncomputable def adjointAlgHom (f : K →ₐ[R] A) : K →ₐ[R] Module.End R A :=
  ((AlgHom.mulLeftRight R A).comp
    (Algebra.TensorProduct.map f ((AlgHom.op f).comp (antipodeAlgHomOp R K)))).comp
      (Bialgebra.comulAlgHom R K)

private theorem adjointAlgHom_eq_sum (f : K →ₐ[R] A) {k : K} {ι : Type*} (r : Repr R k ι) (a : A) :
    adjointAlgHom f k a = ∑ i ∈ r.index, f (r.left i) * a * f (antipode R (r.right i)) := by
  simp [adjointAlgHom, ← r.eq, map_sum]

/-- The covariance relation `f(k) a = (k₁ · a) f(k₂)`. -/
private theorem mul_eq_sum_adjointAlgHom (f : K →ₐ[R] A) {k : K} {ι : Type*} (r : Repr R k ι)
    (a : A) : f k * a = ∑ i ∈ r.index, adjointAlgHom f (r.left i) a * f (r.right i) := by
  let Φ : K ⊗[R] (K ⊗[R] K) →ₗ[R] A := LinearMap.mul' R A ∘ₗ TensorProduct.map
    (LinearMap.mulRight R a ∘ₗ f.toLinearMap)
    (f.toLinearMap ∘ₗ LinearMap.mul' R K ∘ₗ (antipode R).rTensor K)
  have h := congrArg Φ
    (sum_tmul_tmul_eq r (fun i => ℛ R (r.left i)) (fun i => ℛ R (r.right i)))
  simp only [Φ, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    LinearMap.rTensor_tmul, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply] at h
  simp only [adjointAlgHom_eq_sum f (ℛ R _), Finset.sum_mul, mul_assoc, ← map_mul]
  simp only [mul_assoc] at h
  rw [h]
  simp only [← Finset.mul_sum, ← map_sum, sum_antipode_mul_eq_smul, map_smul, map_one,
    mul_smul_comm, mul_one, ← smul_mul_assoc, ← Finset.sum_mul]
  have hr := congrArg (f.toLinearMap ∘ₗ (TensorProduct.rid R K).toLinearMap) (sum_tmul_counit_eq r)
  simp only [LinearMap.comp_apply, map_sum, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
    AlgHom.toLinearMap_apply, map_smul, one_smul] at hr
  rw [hr]

/-- The **adjoint action** `k · a = f(k₁) a f(S k₂)` of a Hopf algebra `K` on an algebra `A` along
an algebra homomorphism `f : K → A`, as a module algebra structure. -/
noncomputable def adjoint (f : K →ₐ[R] A) : LeftModuleAlgebra R K A where
  action := adjointAlgHom f
  action_one k := by
    rw [adjointAlgHom_eq_sum f (ℛ R k)]
    simp only [mul_one, ← map_mul, ← map_sum, sum_mul_antipode_eq_smul, map_smul, map_one]
  action_mul k a b := by
    let r := ℛ R k
    let Φ : K ⊗[R] (K ⊗[R] K) →ₗ[R] A := LinearMap.mul' R A ∘ₗ TensorProduct.map
      ((adjointAlgHom f).toLinearMap.flip a)
      (LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R b ∘ₗ f.toLinearMap)
        (f.toLinearMap ∘ₗ antipode R))
    have h := congrArg Φ
      (sum_tmul_tmul_eq r (fun i => ℛ R (r.left i)) (fun i => ℛ R (r.right i)))
    simp only [Φ, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, LinearMap.flip_apply] at h
    trans ∑ i ∈ r.index, adjointAlgHom f (r.left i) a * adjointAlgHom f (r.right i) b
    · simp only [adjointAlgHom_eq_sum f (ℛ R (r.right _)), Finset.mul_sum]
      rw [← h, adjointAlgHom_eq_sum f r]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [← mul_assoc, ← Finset.sum_mul]
      rw [mul_assoc (f _) a b, ← mul_assoc, mul_eq_sum_adjointAlgHom f (ℛ R (r.left i)) a]
    · simp [r, ← (ℛ R k).eq, Module.endTensorEndAlgHom_apply]

/-- The adjoint action in any representation of the coproduct. -/
theorem adjoint_action_eq_sum (f : K →ₐ[R] A) {k : K} {ι : Type*} (r : Repr R k ι) (a : A) :
    (adjoint f).action k a = ∑ i ∈ r.index, f (r.left i) * a * f (antipode R (r.right i)) :=
  adjointAlgHom_eq_sum f r a

/-- The covariance relation `f(k) a = (k₁ · a) f(k₂)` of the adjoint action. -/
theorem smashCompatible_adjoint (f : K →ₐ[R] A) :
    (adjoint f).SmashCompatible (AlgHom.id R A) f :=
  (smashCompatible_iff (ℛ R)).mpr fun k a => mul_eq_sum_adjointAlgHom f (ℛ R k) a

/-- An algebra homomorphism `g` is equivariant for the adjoint actions along `f` and `g ∘ f`. -/
theorem map_adjoint_action (g : A →ₐ[R] B) (f : K →ₐ[R] A) (k : K) (a : A) :
    g ((adjoint f).action k a) = (adjoint (g.comp f)).action k (g a) := by
  simp [adjoint_action_eq_sum _ (ℛ R k)]

end TauCeti.LeftModuleAlgebra
