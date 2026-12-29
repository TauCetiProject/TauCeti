/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Aut

/-!
# Permutations of ring homomorphisms by postcomposition

`RingAut.toPermRingHom` turns the action of the target ring's automorphisms on ring
homomorphisms into a monoid homomorphism. Its range gives a finite quotient of the
automorphism group whenever there are finitely many ring homomorphisms. The lemmas
`RingAut.coe_mul_comp`, `RingAut.coe_one_comp` and `RingAut.coe_inv_comp_eq_iff` describe the
postcomposition action itself. Separately, `RingAut.toRingHom_one` and `RingAut.toRingHom_mul`
identify the identity automorphism with `RingHom.id` and a product `σ * τ` of automorphisms with
the composite, as ring homomorphisms.
-/

public section

namespace RingAut

variable (R S : Type*) [NonAssocSemiring R] [NonAssocSemiring S]

/-- Automorphisms of `S` permute the homomorphisms from `R` to `S` by postcomposition. -/
def toPermRingHom : RingAut S →* Equiv.Perm (R →+* S) where
  toFun σ :=
    { toFun f := σ.toRingHom.comp f
      invFun f := σ.symm.toRingHom.comp f
      left_inv f := by simp only [← RingHom.comp_assoc,
        σ.symm_toRingHom_comp_toRingHom, RingHom.id_comp]
      right_inv f := by simp only [← RingHom.comp_assoc,
        σ.toRingHom_comp_symm_toRingHom, RingHom.id_comp] }
  map_one' := Equiv.ext fun f ↦ RingHom.ext fun x ↦ by simp
  map_mul' σ τ := Equiv.ext fun f ↦ RingHom.ext fun x ↦ (rfl)

/-- Evaluating the permutation associated to `σ` postcomposes the input homomorphism with `σ`. -/
@[simp]
theorem toPermRingHom_apply (σ : RingAut S) (f : R →+* S) :
    toPermRingHom R S σ f = σ.toRingHom.comp f := (rfl)

/-- The inverse of the permutation associated to `σ` postcomposes with `σ⁻¹`. -/
@[simp]
theorem toPermRingHom_symm_apply (σ : RingAut S) (f : R →+* S) :
    (toPermRingHom R S σ).symm f = σ.symm.toRingHom.comp f := (rfl)

variable {R S} in
/-- An automorphism acting trivially on the homomorphisms from `R` to `S` fixes each of them. -/
theorem comp_eq_of_toPermRingHom_eq_one {σ : RingAut S} (h : toPermRingHom R S σ = 1)
    (f : R →+* S) : (σ : S →+* S).comp f = f :=
  DFunLike.congr_fun h f

variable {R S}

/-- As a ring homomorphism, the identity automorphism is the identity. This is not `@[simp]`,
since it would rewrite the left-hand side of `RingAut.coe_one_comp`. -/
theorem toRingHom_one : ((1 : RingAut S) : S →+* S) = RingHom.id S :=
  RingEquiv.toRingHom_refl

/-- As a ring homomorphism, a product `σ * τ` of automorphisms is the composite `σ ∘ τ`. This is
not `@[simp]`, since it would rewrite the left-hand side of `RingAut.coe_mul_comp`. -/
theorem toRingHom_mul (σ τ : RingAut S) :
    ((σ * τ : RingAut S) : S →+* S) = (σ : S →+* S).comp (τ : S →+* S) :=
  RingEquiv.toRingHom_trans τ σ

/-- Postcomposing with a product of automorphisms postcomposes with each factor in turn. -/
@[simp]
theorem coe_mul_comp (σ τ : RingAut S) (f : R →+* S) :
    ((σ * τ : RingAut S) : S →+* S).comp f = (σ : S →+* S).comp ((τ : S →+* S).comp f) := by
  ext
  simp

/-- Postcomposing with the identity automorphism does nothing. -/
@[simp]
theorem coe_one_comp (f : R →+* S) : ((1 : RingAut S) : S →+* S).comp f = f := by
  ext
  simp

/-- Postcomposing with `σ⁻¹` sends `f` to `g` exactly when postcomposing with `σ` sends `g`
to `f`. -/
theorem coe_inv_comp_eq_iff (σ : RingAut S) {f g : R →+* S} :
    ((σ⁻¹ : RingAut S) : S →+* S).comp f = g ↔ f = (σ : S →+* S).comp g := by
  constructor
  · rintro rfl
    rw [← coe_mul_comp, mul_inv_cancel, coe_one_comp]
  · rintro rfl
    rw [← coe_mul_comp, inv_mul_cancel, coe_one_comp]

end RingAut
