/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Bialgebra equivalences

Bialgebra equivalences `A₁ ≃ₐc[R] A₁'` and `A₂ ≃ₐc[R] A₂'` identify the bialgebra homomorphisms
`A₁ →ₐc[R] A₂` with the bialgebra homomorphisms `A₁' →ₐc[R] A₂'`, by conjugation. This is the
bialgebra analogue of Mathlib's `AlgEquiv.arrowCongr`. It is used to compare functors of bialgebra
homomorphisms whose values are only identified up to canonical bialgebra isomorphisms, such as
iterated base changes.

In the same way, a bialgebra equivalence `e : A ≃ₐc[R] B` identifies the convolution algebra of
linear endomorphisms of `A` with that of `B`, by `f ↦ e ∘ f ∘ e⁻¹`.

A bialgebra whose structure map is surjective is trivial: its counit is a bialgebra equivalence
with the base ring. The structure map of a bialgebra is always injective, so surjectivity is the
whole condition. This is the common form of the statement that an affine group is trivial.

## Main definitions

* `BialgEquiv.arrowCongr`: the bijection `(A₁ →ₐc[R] A₂) ≃ (A₁' →ₐc[R] A₂')` induced by two
  bialgebra equivalences.
* `BialgEquiv.convConj`: the isomorphism of convolution algebras
  `WithConv (A →ₗ[R] A) ≃ₐ[R] WithConv (B →ₗ[R] B)` given by conjugation by `e : A ≃ₐc[R] B`.
* `Bialgebra.counitBialgEquivOfSurjective`: the counit as a bialgebra equivalence with the base
  ring, when the structure map is surjective.

## Main results

* `BialgEquiv.symm_trans_apply`: the inverse of a composite applies the two inverses in reverse
  order.
* `BialgEquiv.arrowCongr_apply` and `BialgEquiv.arrowCongr_symm_apply`: it and its inverse are
  conjugation by the two equivalences.
* `BialgEquiv.convConj_apply` and `BialgEquiv.convConj_symm_apply`: the convolution
  isomorphism and its inverse are conjugation by `e` and by `e⁻¹`.
* `Bialgebra.counitBialgEquivOfSurjective_apply` and
  `Bialgebra.counitBialgEquivOfSurjective_symm_apply`: the counit equivalence is the counit, and
  its inverse is the structure map.
-/

public section

namespace BialgEquiv

section Trans

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
  [Algebra R A] [Algebra R B] [Algebra R C]
  [CoalgebraStruct R A] [CoalgebraStruct R B] [CoalgebraStruct R C]

/-- The inverse of a composite bialgebra equivalence applies the two inverses in reverse order. -/
@[simp]
theorem symm_trans_apply (e₁ : A ≃ₐc[R] B) (e₂ : B ≃ₐc[R] C) (z : C) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := by
  apply EquivLike.injective (e₁.trans e₂)
  rw [apply_symm_apply, trans_apply, apply_symm_apply, apply_symm_apply]

end Trans

variable {R A₁ A₂ A₁' A₂' : Type*} [CommSemiring R] [Semiring A₁] [Semiring A₂] [Semiring A₁']
  [Semiring A₂'] [Algebra R A₁] [Algebra R A₂] [Algebra R A₁'] [Algebra R A₂']
  [CoalgebraStruct R A₁] [CoalgebraStruct R A₂] [CoalgebraStruct R A₁'] [CoalgebraStruct R A₂']

/-- If `A₁` is equivalent to `A₁'` and `A₂` is equivalent to `A₂'` as bialgebras, then the type of
bialgebra homomorphisms `A₁ →ₐc[R] A₂` is equivalent to the type of bialgebra homomorphisms
`A₁' →ₐc[R] A₂'`. -/
def arrowCongr (e₁ : A₁ ≃ₐc[R] A₁') (e₂ : A₂ ≃ₐc[R] A₂') : (A₁ →ₐc[R] A₂) ≃ (A₁' →ₐc[R] A₂') where
  toFun f := e₂.toBialgHom.comp (f.comp e₁.symm.toBialgHom)
  invFun f := e₂.symm.toBialgHom.comp (f.comp e₁.toBialgHom)
  left_inv f := by ext; simp
  right_inv f := by ext; simp

/-- `BialgEquiv.arrowCongr e₁ e₂` sends `f` to `e₂ ∘ f ∘ e₁⁻¹`. -/
@[simp]
theorem arrowCongr_apply (e₁ : A₁ ≃ₐc[R] A₁') (e₂ : A₂ ≃ₐc[R] A₂') (f : A₁ →ₐc[R] A₂) :
    arrowCongr e₁ e₂ f = e₂.toBialgHom.comp (f.comp e₁.symm.toBialgHom) :=
  (rfl)

/-- The inverse of `BialgEquiv.arrowCongr e₁ e₂` sends `f` to `e₂⁻¹ ∘ f ∘ e₁`. -/
@[simp]
theorem arrowCongr_symm_apply (e₁ : A₁ ≃ₐc[R] A₁') (e₂ : A₂ ≃ₐc[R] A₂') (f : A₁' →ₐc[R] A₂') :
    (arrowCongr e₁ e₂).symm f = e₂.symm.toBialgHom.comp (f.comp e₁.toBialgHom) :=
  (rfl)

section Convolution

variable {A B : Type*} [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
  [Coalgebra R A] [Coalgebra R B]

open WithConv

/-- A bialgebra equivalence `e : A ≃ₐc[R] B` identifies the convolution algebras of linear
endomorphisms of `A` and of `B`, by `f ↦ e ∘ f ∘ e⁻¹`. It is postcomposition with `e` as an
algebra map followed by precomposition with `e⁻¹` as a coalgebra map. -/
noncomputable def convConj (e : A ≃ₐc[R] B) :
    WithConv (A →ₗ[R] A) ≃ₐ[R] WithConv (B →ₗ[R] B) :=
  AlgEquiv.ofAlgHom
    ((CoalgHom.ofClass e.symm).convPrecomp.comp (AlgHom.ofClass e).convPostcomp)
    ((CoalgHom.ofClass e).convPrecomp.comp (AlgHom.ofClass e.symm).convPostcomp)
    (AlgHom.ext fun f ↦ WithConv.ext <| LinearMap.ext fun b ↦ by simp)
    (AlgHom.ext fun f ↦ WithConv.ext <| LinearMap.ext fun a ↦ by simp)

/-- `BialgEquiv.convConj e` sends `f` to `e ∘ f ∘ e⁻¹`. -/
@[simp]
theorem convConj_apply (e : A ≃ₐc[R] B) (f : WithConv (A →ₗ[R] A)) :
    e.convConj f = toConv (LinearMap.ofClass e ∘ₗ f.ofConv ∘ₗ LinearMap.ofClass e.symm) :=
  (rfl)

/-- The inverse of `BialgEquiv.convConj e` sends `f` to `e⁻¹ ∘ f ∘ e`. -/
@[simp]
theorem convConj_symm_apply (e : A ≃ₐc[R] B) (f : WithConv (B →ₗ[R] B)) :
    e.convConj.symm f = toConv (LinearMap.ofClass e.symm ∘ₗ f.ofConv ∘ₗ LinearMap.ofClass e) :=
  (rfl)

end Convolution

end BialgEquiv

namespace Bialgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- A bialgebra whose structure map is surjective is bialgebra-equivalent to its base ring via
the counit. -/
noncomputable def counitBialgEquivOfSurjective (h : Function.Surjective (algebraMap R A)) :
    A ≃ₐc[R] R :=
  BialgEquiv.ofBijective (counitBialgHom R A)
    ⟨fun x y hxy ↦ by
      obtain ⟨r, rfl⟩ := h x
      obtain ⟨s, rfl⟩ := h y
      simp only [counitBialgHom_apply, counit_algebraMap] at hxy
      rw [hxy],
    counit_surjective⟩

/-- The counit equivalence of a bialgebra with surjective structure map is the counit. -/
@[simp]
theorem counitBialgEquivOfSurjective_apply (h : Function.Surjective (algebraMap R A)) (x : A) :
    counitBialgEquivOfSurjective h x = Coalgebra.counit (R := R) x := by
  rw [counitBialgEquivOfSurjective]
  exact congrFun (BialgEquiv.coe_ofBijective (counitBialgHom R A) _) x

/-- The inverse of the counit equivalence of a bialgebra with surjective structure map is the
structure map. -/
@[simp]
theorem counitBialgEquivOfSurjective_symm_apply (h : Function.Surjective (algebraMap R A))
    (r : R) : (counitBialgEquivOfSurjective h).symm r = algebraMap R A r := by
  let e := counitBialgEquivOfSurjective h
  refine e.toMulEquiv.symm_apply_eq.mpr ?_
  calc
    r = Coalgebra.counit (R := R) (algebraMap R A r) := (counit_algebraMap r).symm
    _ = e (algebraMap R A r) := (counitBialgEquivOfSurjective_apply h _).symm

end Bialgebra
