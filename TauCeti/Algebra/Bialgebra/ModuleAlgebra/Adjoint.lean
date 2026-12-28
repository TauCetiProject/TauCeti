/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.Compatibility

import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.Algebra.Coalgebra.Convolution
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The adjoint action of a Hopf algebra

Let `K` be a Hopf algebra with antipode `S` and `f : K → A` a homomorphism of algebras. The
**adjoint action** `k · a = f(k₁) a f(S k₂)` makes `A` a left `K`-module algebra. For a group
algebra it is conjugation by the units `f(g)`. The pair `(id, f)` satisfies the covariance relation
`f(k) a = (k₁ · a) f(k₂)` of the smash product `A # K`.

## Main definitions and results

* `AlgHom.adjointAction`: the adjoint action along `f`.
* `AlgHom.adjointAction_action_eq_sum`: its formula in any representation of the
  coproduct.
* `AlgHom.smashCompatible_adjointAction`: the covariance relation.

## References

* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS 82, §3.4.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra HopfAlgebra

namespace AlgHom

open TauCeti TauCeti.LeftModuleAlgebra

variable {R K A B : Type*} [CommSemiring R] [Semiring K] [HopfAlgebra R K]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- The algebra map `k ↦ (a ↦ f(k₁) a f(S k₂))` underlying `adjointAction`. -/
private noncomputable def adjointActionAlgHom (f : K →ₐ[R] A) : K →ₐ[R] Module.End R A :=
  ((AlgHom.mulLeftRight R A).comp
    (Algebra.TensorProduct.map f ((AlgHom.op f).comp (antipodeAlgHomOp R K)))).comp
      (Bialgebra.comulAlgHom R K)

/-- The formula for the underlying algebra map in a coproduct representation. -/
private theorem adjointActionAlgHom_eq_sum (f : K →ₐ[R] A) {k : K} {ι : Type*}
    (r : Repr R k ι) (a : A) :
    adjointActionAlgHom f k a = ∑ i ∈ r.index, f (r.left i) * a * f (antipode R (r.right i)) := by
  simp [adjointActionAlgHom, ← r.eq, map_sum]

/-- The covariance relation `f(k) a = (k₁ · a) f(k₂)`. -/
private theorem mul_eq_sum_adjointActionAlgHom (f : K →ₐ[R] A) {k : K} {ι : Type*} (r : Repr R k ι)
    (a : A) : f k * a = ∑ i ∈ r.index, adjointActionAlgHom f (r.left i) a * f (r.right i) := by
  have h := r.sum_mul_assoc (LinearMap.mulRight R a ∘ₗ f.toLinearMap)
    (f.toLinearMap ∘ₗ antipode R) f.toLinearMap
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply] at h
  simp only [adjointActionAlgHom_eq_sum f (ℛ R _)]
  rw [h]
  simp only [← map_mul]
  simp only [← map_sum, sum_antipode_mul_eq_smul, map_smul, map_one,
    mul_smul_comm, mul_one, ← smul_mul_assoc, ← Finset.sum_mul]
  simp only [← map_smul, ← map_sum, sum_smul_counit]

/-- The **adjoint action** `k · a = f(k₁) a f(S k₂)` of a Hopf algebra `K` on an algebra `A` along
an algebra homomorphism `f : K → A`, as a module algebra structure. -/
noncomputable def adjointAction (f : K →ₐ[R] A) : LeftModuleAlgebra R K A where
  action := adjointActionAlgHom f
  action_one k := by
    rw [adjointActionAlgHom_eq_sum f (ℛ R k)]
    simp only [mul_one, ← map_mul, ← map_sum, sum_mul_antipode_eq_smul, map_smul, map_one]
  action_mul k a b := by
    let r := ℛ R k
    have h := r.sum_mul_assoc ((adjointActionAlgHom f).toLinearMap.flip a)
      (LinearMap.mulRight R b ∘ₗ f.toLinearMap) (f.toLinearMap ∘ₗ antipode R)
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
      LinearMap.flip_apply, mul_assoc] at h
    trans ∑ i ∈ r.index, adjointActionAlgHom f (r.left i) a * adjointActionAlgHom f (r.right i) b
    · simp only [adjointActionAlgHom_eq_sum f (ℛ R (r.right _)), mul_assoc]
      rw [← h, adjointActionAlgHom_eq_sum f r]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [← mul_assoc, ← Finset.sum_mul]
      rw [mul_assoc (f _) a b, ← mul_assoc, mul_eq_sum_adjointActionAlgHom f (ℛ R (r.left i)) a]
    · simp [r, ← (ℛ R k).eq, Module.endTensorEndAlgHom_apply]

/-- The adjoint action in any representation of the coproduct. -/
theorem adjointAction_action_eq_sum (f : K →ₐ[R] A) {k : K} {ι : Type*}
    (r : Repr R k ι) (a : A) :
    (adjointAction f).action k a = ∑ i ∈ r.index, f (r.left i) * a * f (antipode R (r.right i)) :=
  adjointActionAlgHom_eq_sum f r a

/-- The covariance relation `f(k) a = (k₁ · a) f(k₂)` of the adjoint action. -/
theorem smashCompatible_adjointAction (f : K →ₐ[R] A) :
    (adjointAction f).SmashCompatible (AlgHom.id R A) f :=
  (smashCompatible_iff (ℛ R)).mpr fun k a => mul_eq_sum_adjointActionAlgHom f (ℛ R k) a

/-- An algebra homomorphism `g` is equivariant for the adjoint actions along `f` and `g ∘ f`. -/
theorem map_adjointAction_action (g : A →ₐ[R] B) (f : K →ₐ[R] A) (k : K) (a : A) :
    g ((adjointAction f).action k a) = (adjointAction (g.comp f)).action k (g a) := by
  simp [adjointAction_action_eq_sum _ (ℛ R k)]

end AlgHom
