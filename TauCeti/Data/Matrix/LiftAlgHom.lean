/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Data.Matrix.Basis

/-!
# Algebra homomorphisms out of matrix algebras

Let `A` and `B` be `R`-algebras. A system of `n × n` matrix units in `B` is a family `ε a b`
with `ε a b * ε c d = δ_bc ε a d` and `∑ a, ε a a = 1`. Given an algebra homomorphism
`σ : A →ₐ[R] B` whose image commutes with a system of matrix units `ε`, the map
`M ↦ ∑ a, ∑ b, σ (M a b) * ε a b` is an algebra homomorphism `Matrix n n A →ₐ[R] B`
(`Matrix.liftAlgHom`). It sends `single a b x` to `σ x * ε a b`, and algebra homomorphisms out of
`Matrix n n A` are determined by their values on the matrices `single a b x`
(`Matrix.algHom_ext`).

This is the standard way to recognize a matrix algebra inside another algebra, for instance a
corner of an algebra presented by generators and relations. The algebra `A` need not be
commutative.
-/

public section

namespace Matrix

variable {n R A B : Type*} [Fintype n] [DecidableEq n] [CommSemiring R] [Semiring A]
  [Algebra R A] [Semiring B] [Algebra R B]

/-- Algebra homomorphisms out of a matrix algebra are determined by their values on the matrices
with a single nonzero entry. -/
@[ext]
theorem algHom_ext {f g : Matrix n n A →ₐ[R] B}
    (h : ∀ a b x, f (single a b x) = g (single a b x)) : f = g :=
  AlgHom.toLinearMap_injective <| ext_linearMap R fun a b => LinearMap.ext fun x => h a b x

section LiftAlgHom

variable (σ : A →ₐ[R] B) (ε : n → n → B)
  (hε : ∀ a b c d, ε a b * ε c d = if b = c then ε a d else 0)
  (hsum : ∑ a, ε a a = 1) (hcomm : ∀ x a b, Commute (σ x) (ε a b))

/-- The algebra homomorphism `Matrix n n A →ₐ[R] B` determined by an algebra homomorphism
`σ : A →ₐ[R] B` and a system of matrix units `ε` of `B` commuting with the image of `σ`. It sends
`M` to `∑ a, ∑ b, σ (M a b) * ε a b`. -/
def liftAlgHom : Matrix n n A →ₐ[R] B :=
  have hsingle (a b c d : n) (x y : A) :
      liftLinear R (fun a b => LinearMap.mulRight R (ε a b) ∘ₗ σ.toLinearMap)
          (single a b x * single c d y) =
        liftLinear R (fun a b => LinearMap.mulRight R (ε a b) ∘ₗ σ.toLinearMap) (single a b x) *
          liftLinear R (fun a b => LinearMap.mulRight R (ε a b) ∘ₗ σ.toLinearMap)
            (single c d y) := by
    simp only [liftLinear_single, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulRight_apply]
    rw [mul_assoc, ← mul_assoc (ε a b), ← (hcomm y a b).eq, mul_assoc, ← mul_assoc, hε]
    by_cases hbc : b = c
    · subst hbc
      simp [single_mul_single_same, map_mul]
    · simp [hbc]
  AlgHom.ofLinearMap (liftLinear R (fun a b => LinearMap.mulRight R (ε a b) ∘ₗ σ.toLinearMap))
    (by
      rw [liftLinear_apply]
      simp_rw [Matrix.one_apply]
      simp [apply_ite, hsum])
    (fun M N => by
      induction M using Matrix.induction_on' with
      | h_zero => simp
      | h_add M M' hM hM' => simp only [add_mul, map_add, hM, hM']
      | h_std_basis a b x =>
        induction N using Matrix.induction_on' with
        | h_zero => simp
        | h_add N N' hN hN' => simp only [mul_add, map_add, hN, hN']
        | h_std_basis c d y => exact hsingle a b c d x y)

theorem liftAlgHom_apply (M : Matrix n n A) :
    liftAlgHom σ ε hε hsum hcomm M = ∑ a, ∑ b, σ (M a b) * ε a b := by
  simp [liftAlgHom, liftLinear_apply]

@[simp]
theorem liftAlgHom_single (a b : n) (x : A) :
    liftAlgHom σ ε hε hsum hcomm (single a b x) = σ x * ε a b := by
  simp [liftAlgHom]

/-- An algebra homomorphism out of `Matrix n n A` sending `single a b x` to `σ x * ε a b` is
`liftAlgHom`. -/
theorem eq_liftAlgHom (f : Matrix n n A →ₐ[R] B)
    (hf : ∀ a b x, f (single a b x) = σ x * ε a b) : f = liftAlgHom σ ε hε hsum hcomm :=
  algHom_ext fun a b x => by rw [hf, liftAlgHom_single]

end LiftAlgHom

end Matrix
