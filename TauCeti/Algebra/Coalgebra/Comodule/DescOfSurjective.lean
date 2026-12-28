/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Basic
import TauCeti.Algebra.Module.LinearMap.Descend

/-!
# Factoring a comodule morphism through a surjective morphism

Let `C` be a coalgebra over a commutative semiring `R`. A morphism of right `C`-comodules
`f : M → P` which identifies all elements that a surjective morphism `p : M → N` identifies factors
uniquely through `p`, and the factorization `N → P` is again a morphism of comodules. Its linear map
is `LinearMap.descend`. The dual
statement, about an injective morphism into the target, is
`TauCeti.Comodule.Hom.codRestrictOfInjective`; it needs a flat coalgebra, this one does not.

## Main declarations

* `TauCeti.Comodule.Hom.descOfSurjective`: the factorization of `f` through `p`.
* `TauCeti.Comodule.Hom.descOfSurjective_apply` and
  `TauCeti.Comodule.Hom.descOfSurjective_comp`: composing `p` with the factorization recovers `f`.
* `TauCeti.Comodule.Hom.descOfSurjective_unique`: it is the only morphism with this property.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule.Hom

variable {R C M N P : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]
  [AddCommMonoid N] [Module R N] [Comodule R C N]
  [AddCommMonoid P] [Module R P] [Comodule R C P]

/-- The factorization of a comodule morphism `f : M → P` through a surjective comodule morphism
`p : M → N` which identifies no more elements than `f`, as a morphism of comodules `N → P`. -/
noncomputable def descOfSurjective (f : Hom R C M P) (p : Hom R C M N)
    (hp : Function.Surjective p) (h : ∀ x y, p x = p y → f x = f y) : Hom R C N P where
  toLinearMap := p.toLinearMap.descend (by rwa [coe_toLinearMap]) f.toLinearMap
    (by simpa only [coe_toLinearMap] using h)
  map_coact := by
    have hp' : Function.Surjective p.toLinearMap := by rwa [coe_toLinearMap]
    refine (LinearMap.cancel_right hp').mp ?_
    rw [LinearMap.comp_assoc, ← p.map_coact, ← LinearMap.comp_assoc, ← TensorProduct.map_comp,
      LinearMap.descend_comp, LinearMap.id_comp, LinearMap.comp_assoc, LinearMap.descend_comp,
      f.map_coact]

/-- The factorization of `f` through `p` sends `p m` to `f m`. -/
@[simp]
theorem descOfSurjective_apply (f : Hom R C M P) (p : Hom R C M N)
    (hp : Function.Surjective p) (h : ∀ x y, p x = p y → f x = f y) (m : M) :
    f.descOfSurjective p hp h (p m) = f m :=
  p.toLinearMap.descend_apply _ f.toLinearMap _ m

/-- Composing the factorization of `f` through `p` with `p` recovers `f`. -/
@[simp]
theorem descOfSurjective_comp (f : Hom R C M P) (p : Hom R C M N)
    (hp : Function.Surjective p) (h : ∀ x y, p x = p y → f x = f y) :
    (f.descOfSurjective p hp h).comp p = f :=
  ext fun m ↦ descOfSurjective_apply f p hp h m

/-- The factorization of `f` through `p` is the only morphism whose composite with `p` is `f`. -/
theorem descOfSurjective_unique (f : Hom R C M P) (p : Hom R C M N)
    (hp : Function.Surjective p) (h : ∀ x y, p x = p y → f x = f y) (g : Hom R C N P)
    (hg : g.comp p = f) : g = f.descOfSurjective p hp h :=
  ext <| hp.forall.mpr fun m ↦
    (DFunLike.congr_fun hg m).trans (f.descOfSurjective_apply p hp h m).symm

end TauCeti.Comodule.Hom
