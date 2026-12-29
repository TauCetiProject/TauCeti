/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# The adic completion functor on modules

For a commutative ring `R` and an ideal `I` of `R`, `M ↦ AdicCompletion I M` is a functor
`ModuleCat.adicCompletion I : ModuleCat R ⥤ ModuleCat R`, acting on morphisms by
`AdicCompletion.map`. Mathlib's `AdicCompletion.map I` is linear in the map, so the functor is
additive and preserves finite biproducts, in particular binary products of modules, and it is
`R`-linear.

## Main definitions and results

* `ModuleCat.adicCompletion`: the `I`-adic completion functor on `R`-modules, with
  `ModuleCat.adicCompletion_obj`, `ModuleCat.adicCompletion_map_hom` and
  `ModuleCat.adicCompletion_map_hom_of`.
* `ModuleCat.adicCompletionOf`: the natural map from a module to its completion.
* `ModuleCat.adicCompletionCongr`: completions along equal ideals are isomorphic functors.
* `ModuleCat.adicCompletion_additive`, `ModuleCat.adicCompletion_linear`: the functor is additive
  and `R`-linear.
-/

public section

open CategoryTheory

universe u v

namespace ModuleCat

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The `I`-adic completion functor `M ↦ AdicCompletion I M` on `R`-modules. -/
noncomputable abbrev adicCompletion : ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj M := of R (AdicCompletion I M.carrier)
  map f := ofHom ((AdicCompletion.map I f.hom).restrictScalars R)
  map_id M := hom_ext (by ext; simp)
  map_comp f g := hom_ext (by ext; simp)

/-- The object of the completion functor at `M` is `AdicCompletion I M`. -/
@[simp]
theorem adicCompletion_obj (M : ModuleCat.{v} R) :
    (adicCompletion I).obj M = of R (AdicCompletion I M.carrier) :=
  (rfl)

/-- The completion functor acts on maps by `AdicCompletion.map`. Not `@[simp]`: `simp` unfolds the
functor and proves it. -/
theorem adicCompletion_map_hom {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    ((adicCompletion I).map f).hom = (AdicCompletion.map I f.hom).restrictScalars R :=
  (rfl)

/-- The completion functor sends the class of `x` to the class of `f x`. Since `simp` unfolds the
functor, `dsimp%` puts the left-hand side in the unfolded form. -/
@[simp]
theorem adicCompletion_map_hom_of {M N : ModuleCat.{v} R} (f : M ⟶ N) (x : M) :
    dsimp% only [hom_ofHom, LinearMap.coe_restrictScalars]
      (((adicCompletion I).map f).hom (AdicCompletion.of I M x) =
        AdicCompletion.of I N (f.hom x)) :=
  AdicCompletion.map_of I f.hom x

/-- The canonical map `M → AdicCompletion I M`, natural in the module `M`. -/
noncomputable def adicCompletionOf : 𝟭 (ModuleCat.{v} R) ⟶ adicCompletion.{u, v} I where
  app M := ofHom (AdicCompletion.of I M)
  naturality _ _ f := hom_ext <| LinearMap.ext fun x ↦ (AdicCompletion.map_of I f.hom x).symm

/-- The components of `adicCompletionOf` are the maps `AdicCompletion.of`. -/
@[simp]
theorem adicCompletionOf_app_hom (M : ModuleCat.{v} R) :
    ((adicCompletionOf I).app M).hom = AdicCompletion.of I M :=
  (rfl)

/-- The completion functors along equal ideals are isomorphic. -/
noncomputable def adicCompletionCongr {I J : Ideal R} (h : I = J) :
    adicCompletion.{u, v} I ≅ adicCompletion.{u, v} J :=
  eqToIso (congrArg adicCompletion h)

/-- The comparison of completions along equal ideals sends the class of `x` to the class of `x`. -/
@[simp]
theorem adicCompletionCongr_hom_app_of {I J : Ideal R} (h : I = J) (M : ModuleCat.{v} R) (x : M) :
    ((adicCompletionCongr h).hom.app M).hom (AdicCompletion.of I M x) =
      AdicCompletion.of J M x := by
  subst h
  rfl

/-- The inverse comparison of completions along equal ideals sends the class of `x` to the class
of `x`. -/
@[simp]
theorem adicCompletionCongr_inv_app_of {I J : Ideal R} (h : I = J) (M : ModuleCat.{v} R) (x : M) :
    ((adicCompletionCongr h).inv.app M).hom (AdicCompletion.of J M x) =
      AdicCompletion.of I M x := by
  subst h
  rfl

/-- The comparison of completions along the equality `I = I` is the identity. -/
@[simp]
theorem adicCompletionCongr_refl :
    adicCompletionCongr.{u, v} (rfl : I = I) = Iso.refl (adicCompletion.{u, v} I) :=
  (rfl)

/-- The inverse of the comparison along `I = J` is the comparison along `J = I`. -/
theorem adicCompletionCongr_symm {I J : Ideal R} (h : I = J) :
    (adicCompletionCongr.{u, v} h).symm = adicCompletionCongr.{u, v} h.symm := by
  subst h
  rfl

/-- The completion functor is additive. -/
instance adicCompletion_additive : (adicCompletion.{u, v} I).Additive where
  map_add {_ _ f g} := hom_ext (by
    simp only [hom_add, _root_.map_add, LinearMap.restrictScalars_add, hom_ofHom])

/-- The completion functor is `R`-linear. -/
instance adicCompletion_linear : (adicCompletion.{u, v} I).Linear R where
  map_smul f r := hom_ext (by
    simp only [hom_smul, _root_.map_smul, LinearMap.restrictScalars_smul, hom_ofHom])

end ModuleCat
