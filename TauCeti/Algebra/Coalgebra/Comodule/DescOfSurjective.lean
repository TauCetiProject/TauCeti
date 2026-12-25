/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Basic

/-!
# Factoring a comodule morphism through a surjective morphism

Let `C` be a coalgebra over a commutative semiring `R`. A morphism of right `C`-comodules
`f : M → P` which identifies all elements that a surjective morphism `p : M → N` identifies factors
uniquely through `p`, and the factorization `N → P` is again a morphism of comodules. The dual
statement, about an injective morphism into the target, is
`TauCeti.Comodule.Hom.codRestrictOfInjective`; it needs a flat coalgebra, this one does not.

## Main declarations

* `TauCeti.Comodule.Hom.descOfSurjective`: the factorization of `f` through `p`.
* `TauCeti.Comodule.Hom.descOfSurjective_apply` and
  `TauCeti.Comodule.Hom.descOfSurjective_comp`: composing `p` with the factorization recovers `f`.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule.Hom

variable {R C M N P : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]
  [AddCommMonoid N] [Module R N] [Comodule R C N]
  [AddCommMonoid P] [Module R P] [Comodule R C P]

/-- The linear map underlying the factorization. -/
private noncomputable def descLinearMap (f : Hom R C M P) (p : Hom R C M N)
    (hp : Function.Surjective p) (h : ∀ x y, p x = p y → f x = f y) : N →ₗ[R] P where
  toFun n := f (Function.surjInv hp n)
  map_add' m n := by
    rw [← map_add]
    refine h _ _ ?_
    rw [map_add, Function.surjInv_eq hp, Function.surjInv_eq hp, Function.surjInv_eq hp]
  map_smul' r n := by
    rw [RingHom.id_apply, ← map_smul]
    refine h _ _ ?_
    rw [map_smul, Function.surjInv_eq hp, Function.surjInv_eq hp]

private theorem descLinearMap_comp (f : Hom R C M P) (p : Hom R C M N)
    (hp : Function.Surjective p) (h : ∀ x y, p x = p y → f x = f y) :
    descLinearMap f p hp h ∘ₗ p.toLinearMap = f.toLinearMap :=
  LinearMap.ext fun _ ↦ h _ _ (Function.surjInv_eq hp _)

/-- The factorization of a comodule morphism `f : M → P` through a surjective comodule morphism
`p : M → N` which identifies no more elements than `f`, as a morphism of comodules `N → P`. -/
noncomputable def descOfSurjective (f : Hom R C M P) (p : Hom R C M N)
    (hp : Function.Surjective p) (h : ∀ x y, p x = p y → f x = f y) : Hom R C N P where
  toLinearMap := descLinearMap f p hp h
  map_coact := by
    refine (LinearMap.cancel_right (show Function.Surjective p.toLinearMap from hp)).mp ?_
    rw [LinearMap.comp_assoc, ← p.map_coact, ← LinearMap.comp_assoc, ← TensorProduct.map_comp,
      descLinearMap_comp, LinearMap.id_comp, LinearMap.comp_assoc, descLinearMap_comp, f.map_coact]

/-- The factorization of `f` through `p` sends `p m` to `f m`. -/
@[simp]
theorem descOfSurjective_apply (f : Hom R C M P) (p : Hom R C M N)
    (hp : Function.Surjective p) (h : ∀ x y, p x = p y → f x = f y) (m : M) :
    f.descOfSurjective p hp h (p m) = f m :=
  LinearMap.congr_fun (descLinearMap_comp f p hp h) m

/-- Composing the factorization of `f` through `p` with `p` recovers `f`. -/
@[simp]
theorem descOfSurjective_comp (f : Hom R C M P) (p : Hom R C M N)
    (hp : Function.Surjective p) (h : ∀ x y, p x = p y → f x = f y) :
    (f.descOfSurjective p hp h).comp p = f :=
  ext fun m ↦ descOfSurjective_apply f p hp h m

end TauCeti.Comodule.Hom
