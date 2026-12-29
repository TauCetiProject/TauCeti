/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# The sheaf of `A`-modules associated with an `A`-module

For a commutative ring `A`, composing `M ↦ M~` with `AlgebraicGeometry.modulesSpecToSheaf`, which
restricts the scalars of the sections of an `𝒪_{Spec A}`-module along `A ≅ Γ(Spec A, ⊤)`, gives a
functor from `A`-modules to sheaves of `A`-modules on the underlying space of `Spec A`. This file
shows that it is exact: after forgetting the module structures it is the underlying abelian sheaf of
the `𝒪_{Spec A}`-module `M~`, which is exact in `M`
(`TauCeti.AlgebraicGeometry.preservesFiniteLimits_tildeFunctor`), and forgetting the module
structures of sheaves reflects finite limits and colimits.

## Main declarations

* `TauCeti.AlgebraicGeometry.tildeSheafFunctor A`: the functor `M ↦ M~` from `A`-modules to
  sheaves of `A`-modules on `Spec A`.
* `TauCeti.AlgebraicGeometry.preservesFiniteLimits_tildeSheafFunctor`,
  `TauCeti.AlgebraicGeometry.preservesFiniteColimits_tildeSheafFunctor`: it is exact.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

noncomputable section

variable (A : CommRingCat.{u})

/-- The functor `M ↦ M~` from `A`-modules to sheaves of `A`-modules on the underlying topological
space of `Spec A`. -/
abbrev tildeSheafFunctor : ModuleCat.{u} A ⥤ TopCat.Sheaf (ModuleCat.{u} A) (Spec A) :=
  tilde.functor A ⋙ modulesSpecToSheaf

/-- Forgetting the module structures of the sheaves of `A`-modules `M~` gives the underlying
abelian sheaves of the `𝒪_{Spec A}`-modules `M~`. -/
private lemma tildeSheafFunctor_comp_sheafCompose_forget₂ :
    tildeSheafFunctor A ⋙ sheafCompose (Opens.grothendieckTopology (Spec A))
        (forget₂ (ModuleCat.{u} A) AddCommGrpCat) =
      tilde.functor A ⋙ Scheme.Modules.toSheaf (Spec A) :=
  rfl

/-- The functor `M ↦ M~` to sheaves of `A`-modules preserves finite limits, since it does after
forgetting the module structures, which reflects finite limits. -/
instance preservesFiniteLimits_tildeSheafFunctor : PreservesFiniteLimits (tildeSheafFunctor A) :=
  have : PreservesFiniteLimits (tildeSheafFunctor A ⋙ sheafCompose
      (Opens.grothendieckTopology (Spec A)) (forget₂ (ModuleCat.{u} A) AddCommGrpCat)) := by
    rw [tildeSheafFunctor_comp_sheafCompose_forget₂]
    infer_instance
  preservesFiniteLimits_of_reflects_of_preserves _
    (sheafCompose (Opens.grothendieckTopology (Spec A)) (forget₂ (ModuleCat.{u} A) AddCommGrpCat))

/-- The functor `M ↦ M~` to sheaves of `A`-modules preserves finite colimits, since it does after
forgetting the module structures, which reflects finite colimits. -/
instance preservesFiniteColimits_tildeSheafFunctor :
    PreservesFiniteColimits (tildeSheafFunctor A) :=
  have : PreservesFiniteColimits (tildeSheafFunctor A ⋙ sheafCompose
      (Opens.grothendieckTopology (Spec A)) (forget₂ (ModuleCat.{u} A) AddCommGrpCat)) := by
    rw [tildeSheafFunctor_comp_sheafCompose_forget₂]
    infer_instance
  preservesFiniteColimits_of_reflects_of_preserves _
    (sheafCompose (Opens.grothendieckTopology (Spec A)) (forget₂ (ModuleCat.{u} A) AddCommGrpCat))

/-- The functor `M ↦ M~` to sheaves of `A`-modules is additive. -/
instance additive_tildeSheafFunctor : (tildeSheafFunctor A).Additive :=
  Functor.additive_of_preserves_binary_products _

end

end AlgebraicGeometry

end TauCeti
