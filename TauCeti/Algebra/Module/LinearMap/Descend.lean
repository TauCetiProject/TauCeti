/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Descending a linear map along a surjection

A semilinear map which is constant on the fibres of a surjective linear map `g : M → N` descends
to `N`, in a unique way. Mathlib's `LinearMap.liftOfSurjective` asks for an inclusion of kernels, so
it needs modules with subtraction. The statements here hold for modules over a semiring. The
version for algebra homomorphisms is `AlgHom.descend`.

## Main declarations

* `LinearMap.descend`: the descended map.
* `LinearMap.descend_apply`, `LinearMap.descend_comp`: its composite with `g` is the given map.
* `LinearMap.descend_unique`: it is the only such map.
-/

public section

namespace LinearMap

variable {R S M N P : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module S P]

/-- A semilinear map `f : M → P` that is constant on the fibres of a surjective linear map
`g : M → N` descends to `N → P`. -/
noncomputable def descend (g : M →ₗ[R] N) (hg : Function.Surjective g) (f : M →ₛₗ[σ] P)
    (h : ∀ x y, g x = g y → f x = f y) : N →ₛₗ[σ] P where
  toFun n := f (Function.surjInv hg n)
  map_add' m n := (h _ _ (by rw [map_add, Function.surjInv_eq hg, Function.surjInv_eq hg,
    Function.surjInv_eq hg])).trans (map_add f _ _)
  map_smul' c n := (h _ _ (by rw [map_smul, Function.surjInv_eq hg,
    Function.surjInv_eq hg])).trans (f.map_smulₛₗ c _)

/-- The descent of `f` along `g` sends `g m` to `f m`. -/
@[simp]
theorem descend_apply (g : M →ₗ[R] N) (hg : Function.Surjective g) (f : M →ₛₗ[σ] P)
    (h : ∀ x y, g x = g y → f x = f y) (m : M) : g.descend hg f h (g m) = f m :=
  h _ _ (Function.surjInv_eq hg (g m))

/-- The descent of `f` along `g`, composed with `g`, is `f`. -/
@[simp]
theorem descend_comp (g : M →ₗ[R] N) (hg : Function.Surjective g) (f : M →ₛₗ[σ] P)
    (h : ∀ x y, g x = g y → f x = f y) : (g.descend hg f h).comp g = f :=
  LinearMap.ext (g.descend_apply hg f h)

/-- The descent of `f` along `g` is the only semilinear map whose composite with `g` is `f`. -/
theorem descend_unique (g : M →ₗ[R] N) (hg : Function.Surjective g) (f : M →ₛₗ[σ] P)
    (h : ∀ x y, g x = g y → f x = f y) (k : N →ₛₗ[σ] P) (hk : k.comp g = f) :
    k = g.descend hg f h :=
  LinearMap.ext <| hg.forall.mpr fun m ↦
    (LinearMap.congr_fun hk m).trans (g.descend_apply hg f h m).symm

end LinearMap
