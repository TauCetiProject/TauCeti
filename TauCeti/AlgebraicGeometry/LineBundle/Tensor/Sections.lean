/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Products of sections of a line bundle commute

The self-braiding of a line bundle `L` is the identity, so the products `s ⊗ t` and `t ⊗ s` of two
sections of `L` are equal, and so are `(n ⊗ s) ⊗ t` and `(n ⊗ t) ⊗ s` for a section `n` of a sheaf
of modules.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.tmulRight_comm`: `t ⊗ s = s ⊗ t`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.tmulRight_tmulRight_comm`:
  `(n ⊗ s) ⊗ t = (n ⊗ t) ⊗ s`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} (L : InvertibleSheaf X)

/-- **Sections of a line bundle commute.** For sections `s`, `t` of a line bundle `L`, the sections
`t ⊗ s` and `s ⊗ t` of `L ⊗ L` are equal. -/
theorem tmulRight_comm {U : X.Opens} (s t : Γ(L.obj, U)) :
    tmulRight L.obj s t = tmulRight L.obj t s := by
  rw [← braiding_hom_app_tmulRight L.obj s t, L.braiding_self_hom, Hom.id_app,
    ConcreteCategory.id_apply]

/-- For sections `s`, `t` of a line bundle `L` and `n` of a sheaf of modules `N`, the sections
`(n ⊗ s) ⊗ t` and `(n ⊗ t) ⊗ s` of `(N ⊗ L) ⊗ L` are equal. -/
theorem tmulRight_tmulRight_comm (N : X.Modules) {U : X.Opens} (s t : Γ(L.obj, U)) (n : Γ(N, U)) :
    tmulRight (N ⊗ L.obj) t (tmulRight N s n) = tmulRight (N ⊗ L.obj) s (tmulRight N t n) := by
  have hinj : Function.Injective ((α_ N L.obj L.obj).hom.app U) :=
    (ConcreteCategory.bijective_of_isIso _).injective
  refine hinj ?_
  rw [associator_hom_app_tmulRight, associator_hom_app_tmulRight, L.tmulRight_comm]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
