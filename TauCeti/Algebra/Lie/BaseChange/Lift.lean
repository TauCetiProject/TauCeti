/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Hom

/-!
# The universal property of a base change of Lie algebras

Let `f : L →ₗ⁅R⁆ L'` be a homomorphism of Lie algebras over `R` that exhibits the Lie algebra `L'`
over the `R`-algebra `A` as the base change of `L`, in Mathlib's sense `IsBaseChange A f`. Every
homomorphism `g : L →ₗ⁅R⁆ L''` of Lie algebras over `R` into a Lie algebra `L''` over `A` then
extends along `f` to a homomorphism of Lie algebras over `A` from `L'` to `L''`, and the extension
is the only `A`-linear map from `L'` that agrees with `g` on the image of `f`. It is the extension
of scalars `LieHom.liftBaseChange A g` read through the isomorphism
`IsBaseChange.lieEquiv : A ⊗[R] L ≃ₗ⁅A⁆ L'`, and the Lie algebra form of Mathlib's
`IsBaseChange.lift`. For instance, a homomorphism of real Lie algebras out of a real form of a
complex Lie algebra extends complex-linearly to it.

## Main definitions

* `IsBaseChange.lieLift`: the extension `L' →ₗ⁅A⁆ L''` of `g` along a base change `f`.

## Main results

* `IsBaseChange.lieLift_apply`: the extension sends `f x` to `g x`.
* `IsBaseChange.lieLift_unique`: it is the only `A`-linear map from `L'` with these values.
* `IsBaseChange.coe_lieLift`: its underlying linear map is Mathlib's `IsBaseChange.lift`.
-/

public section

namespace IsBaseChange

variable {R A L L' L'' : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra A L'] [LieAlgebra R L']
  [IsScalarTower R A L'] [LieRing L''] [LieAlgebra A L''] [LieAlgebra R L'']
  [IsScalarTower R A L''] {f : L →ₗ⁅R⁆ L'} (h : IsBaseChange A (f : L →ₗ[R] L'))
  (g : L →ₗ⁅R⁆ L'')

/-- **The universal property of a base change of Lie algebras.** If `f` exhibits `L'` as the base
change of `L` along `R → A`, a homomorphism `g` of Lie algebras over `R` from `L` into a Lie
algebra `L''` over `A` extends to the homomorphism of Lie algebras over `A` from `L'` that sends
`f x` to `g x` (`IsBaseChange.lieLift_apply`): the extension of scalars
`LieHom.liftBaseChange A g` composed with the inverse of `IsBaseChange.lieEquiv`. -/
noncomputable def lieLift : L' →ₗ⁅A⁆ L'' :=
  (g.liftBaseChange A).comp h.lieEquiv.symm.toLieHom

/-- The extension of `g` along a base change `f` sends `f x` to `g x`. -/
@[simp]
theorem lieLift_apply (x : L) : h.lieLift g (f x) = g x := by
  simp [lieLift]

/-- **Uniqueness of the extension along a base change**: an `A`-linear map from `L'` that agrees
with `g` on the image of `f` is the extension `h.lieLift g`. -/
theorem lieLift_unique (φ : L' →ₗ[A] L'') (hφ : ∀ x, φ (f x) = g x) : φ = h.lieLift g :=
  h.algHom_ext _ _ fun x ↦ by simpa using hφ x

/-- The linear map underlying the extension `h.lieLift g` is Mathlib's extension `h.lift g` of the
linear map underlying `g`. -/
theorem coe_lieLift : (h.lieLift g : L' →ₗ[A] L'') = h.lift (g : L →ₗ[R] L'') :=
  (h.lieLift_unique g _ fun x ↦ h.lift_eq _ x).symm

end IsBaseChange
