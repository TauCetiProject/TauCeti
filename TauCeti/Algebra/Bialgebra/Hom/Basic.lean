/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.TensorProduct.Ideal

/-!
# Basic facts about bialgebra morphisms

`BialgHom.toCoalgHom_eq_ofClass` identifies the structure projection to a coalgebra morphism
with the coercion `CoalgHom.ofClass`. `BialgHom.toCoalgHom_toLinearMap` identifies the linear map
underlying that coalgebra morphism with the linear map underlying the bialgebra morphism; it
complements Mathlib's `BialgHom.toAlgHom_toLinearMap`, which concerns the algebra morphism.
`BialgHom.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap` compares the two.

`BialgHom.id_toRingHom` and `BialgHom.comp_toRingHom` identify the direct ring-homomorphism
coercions of the identity and composition. They complement Mathlib's `BialgHom.id_toAlgHom`
and `BialgHom.comp_toAlgHom`, which concern the algebra-homomorphism coercions.
`BialgHom.cancel_left` cancels an injective morphism on the left of a composite.

The ordinary kernel of a bialgebra morphism is killed by the counit, and its comultiplication
lies in the kernel of the tensor-square map. These facts require only the algebra and coalgebra
structures used to define a bialgebra morphism, without an antipode. Over a commutative ring, the
kernel of a surjective bialgebra morphism `f : A →ₐc[R] B` is a coideal: its comultiplication lies
in `ker f ⊗ A + A ⊗ ker f`
(`BialgHom.comul_mem_leftTensorIdeal_sup_rightTensorIdeal_of_surjective`).
`BialgHom.mem_ker_toAlgHom_toRingHom` reads membership in the kernel of the underlying ring
homomorphism as vanishing under the bialgebra morphism.

`Bialgebra.unitBialgHom_apply` evaluates Mathlib's unit bialgebra morphism as the structure map.
The composite of the unit with the counit is the trivial morphism, and its composites with other
bialgebra morphisms are trivial (`BialgHom.comp_unitBialgHom_comp_counitBialgHom`,
`BialgHom.unitBialgHom_comp_counitBialgHom_comp`).
`BialgHom.comulAlgHom_apply_map` evaluates the comultiplication at the image of a bialgebra
morphism.

A sequence of bialgebra morphisms `g n : A n →ₐc[R] A (n + 1)` determines, for `i ≤ j`, the
composite `BialgHom.natLERec g i j : A i →ₐc[R] A j`. These composites form a directed system over
`ℕ` (`BialgHom.natLERec.directedSystem`), which is how sequential directed colimits of bialgebras
are usually presented.
-/

public section

namespace BialgHom

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [CoalgebraStruct R A]

/-- The ring homomorphism underlying the identity bialgebra morphism is the identity. -/
@[simp]
theorem id_toRingHom : (BialgHom.id R A : A →+* A) = RingHom.id A := rfl

variable {R A}
/-- Forget the coalgebra structure of bialgebra endomorphisms, preserving composition. -/
-- Twisting modules by a group action needs the underlying algebra map by definition.
@[expose]
def toAlgHomMonoidHom : (A →ₐc[R] A) →* (A →ₐ[R] A) where
  toFun := BialgHom.toAlgHom
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The forgetful monoid homomorphism sends an endomorphism to its underlying algebra map. -/
@[simp]
theorem toAlgHomMonoidHom_apply (f : A →ₐc[R] A) :
    toAlgHomMonoidHom f = (f : A →ₐ[R] A) := (rfl)

variable {B : Type*} [Semiring B] [Algebra R B] [CoalgebraStruct R B]

/-- The coalgebra morphism underlying a bialgebra morphism is its coercion to a coalgebra
morphism. -/
theorem toCoalgHom_eq_ofClass (f : A →ₐc[R] B) : f.toCoalgHom = CoalgHom.ofClass f :=
  rfl

/-- The linear map underlying the coalgebra morphism of a bialgebra morphism is the linear map
underlying the bialgebra morphism. -/
theorem toCoalgHom_toLinearMap (f : A →ₐc[R] B) :
    ((f.toCoalgHom : A →ₗc[R] B) : A →ₗ[R] B) = f :=
  rfl

/-- The linear maps underlying the coalgebra morphism and the algebra morphism of a bialgebra
morphism are equal. -/
theorem toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap (f : A →ₐc[R] B) :
    f.toCoalgHom.toLinearMap = (f : A →ₐ[R] B).toLinearMap := by
  rw [CoalgHom.toLinearMap_eq_ofClass, toCoalgHom_toLinearMap, AlgHom.toLinearMap_eq_coe,
    toAlgHom_toLinearMap]

/-- The ring homomorphism underlying a composite of bialgebra morphisms is the composite
of the underlying ring homomorphisms. -/
@[simp]
theorem comp_toRingHom {C : Type*} [Semiring C] [Algebra R C] [CoalgebraStruct R C]
    (g : B →ₐc[R] C) (f : A →ₐc[R] B) :
    (g.comp f : A →+* C) = (g : B →+* C).comp (f : A →+* B) := by
  ext x
  simp only [RingHom.coe_coe, BialgHom.coe_comp, RingHom.coe_comp, Function.comp_apply]

/-- Composition with an injective bialgebra morphism can be cancelled on the left. -/
theorem cancel_left {C : Type*} [Semiring C] [Algebra R C] [CoalgebraStruct R C]
    {g₁ g₂ : A →ₐc[R] B} {f : B →ₐc[R] C} (hf : Function.Injective f) :
    f.comp g₁ = f.comp g₂ ↔ g₁ = g₂ := by
  simp only [BialgHom.ext_iff, comp_apply, hf.eq_iff]

/-- The tensor-square map sends the comultiplication of an element in the kernel of a
bialgebra morphism to zero. -/
theorem comul_mem_ker_tensorProduct_map (f : A →ₐc[R] B) {x : A}
    (hx : x ∈ RingHom.ker (f.toAlgHom : A →+* B)) :
    Coalgebra.comul (R := R) x ∈
      RingHom.ker (Algebra.TensorProduct.map f.toAlgHom f.toAlgHom :
        TensorProduct R A A →+* TensorProduct R B B) := by
  simp only [RingHom.mem_ker, RingHom.coe_coe, coe_toAlgHom] at hx
  rw [RingHom.mem_ker]
  calc
    Algebra.TensorProduct.map f.toAlgHom f.toAlgHom (Coalgebra.comul (R := R) x) =
        Coalgebra.comul (R := R) (f x) := CoalgHomClass.map_comp_comul_apply f x
    _ = 0 := by rw [hx, map_zero]

/-- The counit vanishes on the ordinary kernel of a bialgebra morphism. -/
theorem counit_eq_zero_of_mem_ker (f : A →ₐc[R] B) {x : A}
    (hx : x ∈ RingHom.ker (f.toAlgHom : A →+* B)) : Coalgebra.counit (R := R) x = 0 := by
  simp only [RingHom.mem_ker, RingHom.coe_coe, coe_toAlgHom] at hx
  rw [← CoalgHomClass.counit_comp_apply f x, hx, map_zero]

/-- Membership in the kernel of the ring homomorphism underlying a bialgebra morphism is
vanishing under the morphism. -/
theorem mem_ker_toAlgHom_toRingHom {f : A →ₐc[R] B} {x : A} :
    x ∈ RingHom.ker f.toAlgHom.toRingHom ↔ f x = 0 :=
  Iff.rfl

end BialgHom

namespace BialgHom

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [CoalgebraStruct R A] [CoalgebraStruct R B]

/-- The kernel of a surjective bialgebra morphism `f : A →ₐc[R] B` is a coideal: the
comultiplication of an element of the kernel lies in `ker f ⊗ A + A ⊗ ker f`. Surjectivity
identifies this ideal with the kernel of the tensor-square map. -/
theorem comul_mem_leftTensorIdeal_sup_rightTensorIdeal_of_surjective (f : A →ₐc[R] B)
    (hf : Function.Surjective f) {x : A} (hx : x ∈ RingHom.ker (f.toAlgHom : A →+* B)) :
    Coalgebra.comul (R := R) x ∈
      Ideal.leftTensorIdeal R A (RingHom.ker (f.toAlgHom : A →+* B)) ⊔
        Ideal.rightTensorIdeal R A (RingHom.ker (f.toAlgHom : A →+* B)) := by
  rw [← AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal
    f.toAlgHom f.toAlgHom hf hf]
  exact f.comul_mem_ker_tensorProduct_map hx

end BialgHom

namespace Bialgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- The unit bialgebra morphism is the structure map. -/
@[simp]
theorem unitBialgHom_apply (r : R) : unitBialgHom R A r = algebraMap R A r := rfl

end Bialgebra

namespace BialgHom

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [Bialgebra R B]

section Trivial

variable {C : Type*} [Semiring C] [Bialgebra R C]

/-- The composite of the trivial morphism `C → A` with a morphism `A → B` is trivial. -/
@[simp]
theorem comp_unitBialgHom_comp_counitBialgHom (f : A →ₐc[R] B) :
    f.comp ((Bialgebra.unitBialgHom R A).comp (Bialgebra.counitBialgHom R C)) =
      (Bialgebra.unitBialgHom R B).comp (Bialgebra.counitBialgHom R C) := by
  -- There is only one morphism from `R` to a bialgebra.
  rw [← comp_assoc]
  exact congrArg (BialgHom.comp · _) ext_of_ring

/-- The composite of a morphism `C → A` with the trivial morphism `A → B` is trivial. -/
@[simp]
theorem unitBialgHom_comp_counitBialgHom_comp (f : C →ₐc[R] A) :
    ((Bialgebra.unitBialgHom R B).comp (Bialgebra.counitBialgHom R A)).comp f =
      (Bialgebra.unitBialgHom R B).comp (Bialgebra.counitBialgHom R C) := by
  -- There is only one morphism from a bialgebra to `R`.
  rw [comp_assoc]
  exact congrArg _ (Subsingleton.elim _ _)

end Trivial

/-- The comultiplication of `B` at `f a` is `(f ⊗ f) (Δ a)`. -/
theorem comulAlgHom_apply_map (f : A →ₐc[R] B) (a : A) :
    Bialgebra.comulAlgHom R B (f a) =
      Algebra.TensorProduct.map (f : A →ₐ[R] B) (f : A →ₐ[R] B) (Bialgebra.comulAlgHom R A a) :=
  (AlgHom.congr_fun (map_comp_comulAlgHom f) a).symm

end BialgHom

namespace BialgHom

variable {R : Type*} [CommSemiring R] {A : ℕ → Type*} [∀ n, Semiring (A n)]
  [∀ n, Bialgebra R (A n)] (g : ∀ n, A n →ₐc[R] A (n + 1))

/-- The composite `A i →ₐc[R] A j`, for `i ≤ j`, of a sequence of bialgebra morphisms
`g k : A k →ₐc[R] A (k + 1)` for `i ≤ k < j`. These are the transition maps of the directed system
generated by `g` (`BialgHom.natLERec.directedSystem`). This is the bialgebra version of Mathlib's
`FirstOrder.Language.DirectedSystem.natLERec` and of `StarAlgHom.natLERec`, whose construction
through `Nat.leRecOn` it follows. -/
noncomputable def natLERec (i j : ℕ) (h : i ≤ j) : A i →ₐc[R] A j :=
  Nat.leRecOn h (fun {k} φ ↦ (g k).comp φ) (BialgHom.id R _)

/-- The composite from a stage to itself is the identity. -/
@[simp]
theorem natLERec_self (i : ℕ) : natLERec g i i le_rfl = BialgHom.id R _ :=
  Nat.leRecOn_self _

/-- The composite to the stage after `k` is `g k` after the composite to `k`. -/
theorem natLERec_succ {i k : ℕ} (h : i ≤ k) :
    natLERec g i (k + 1) (h.trans k.le_succ) = (g k).comp (natLERec g i k h) :=
  Nat.leRecOn_succ h _

/-- The composite from a stage to the next one is `g`. -/
@[simp]
theorem natLERec_self_succ (n : ℕ) (h : n ≤ n + 1) : natLERec g n (n + 1) h = g n := by
  rw [natLERec_succ g le_rfl, natLERec_self, BialgHom.comp_id]

/-- The composites compose. -/
@[simp]
theorem natLERec_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (natLERec g j k hjk).comp (natLERec g i j hij) = natLERec g i k (hij.trans hjk) := by
  induction k, hjk using Nat.le_induction with
  | base => rw [natLERec_self, BialgHom.id_comp]
  | succ k hjk ih => rw [natLERec_succ g hjk, natLERec_succ g (hij.trans hjk), comp_assoc, ih]

instance natLERec.directedSystem : DirectedSystem A fun i j h ↦ natLERec g i j h where
  map_self i a := by rw [natLERec_self, BialgHom.id_apply]
  map_map k j i hij hjk a := by rw [← natLERec_comp g hij hjk, BialgHom.comp_apply]

end BialgHom
