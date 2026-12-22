/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.CategoryTheory.Sites.Point.Monoidal
public import Mathlib.RingTheory.Flat.CategoryTheory
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
public import TauCeti.CategoryTheory.Abelian.Exact
public import TauCeti.CategoryTheory.Sites.Monoidal.Exact
public import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf

/-!
# Flatness of sheaves of modules is tested on stalks

Let `Λ` be a commutative ring and `(C, J)` a site on which sheafification of presheaves of
`Λ`-modules is compatible with tensor products, so that sheaves of `Λ`-modules form a monoidal
category (`CategoryTheory.Sheaf.monoidalCategory`). Call a sheaf `F` of `Λ`-modules flat when
tensoring with `F` preserves finite limits.

At a point `Φ` of the site, the fibre functor is monoidal and sends constant sheaves to their
values, so tensoring a module `M` with the stalk of `F` is the stalk of `F ⊗ M`: the stalks of a
flat sheaf are flat modules. Conversely, if the stalks of `F` at a conservative family of points
are flat, then tensoring with `F` preserves monomorphisms, because the fibre functors jointly
reflect them; as tensoring with `F` is right exact, `F` is flat.

## Main declarations

* `CategoryTheory.GrothendieckTopology.Point.flat_sheafFiber_obj`: the stalks of a flat sheaf
  are flat.
* `CategoryTheory.GrothendieckTopology.Point.mono_sheafFiber_map_whiskerLeft`: on the stalk at a
  point where `F` is flat, tensoring with `F` preserves monomorphisms.
* `CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints.preservesFiniteLimits_tensorLeft_iff`:
  a sheaf of `Λ`-modules is flat if and only if its stalks at a conservative family of points are
  flat.
-/

public section

universe w v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory

attribute [local instance] Sheaf.monoidalCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [LocallySmall.{w} C]
  {Λ : Type w} [CommRing Λ] [HasSheafify J (ModuleCat.{w} Λ)]
  [(J.W (A := ModuleCat.{w} Λ)).IsMonoidal]

namespace GrothendieckTopology.Point

variable (Φ : Point.{w} J)

/-- **The stalks of a flat sheaf are flat.** If tensoring with a sheaf of `Λ`-modules `F`
preserves finite limits, then the stalk of `F` at any point is a flat `Λ`-module. -/
theorem flat_sheafFiber_obj (F : Sheaf J (ModuleCat.{w} Λ))
    [PreservesFiniteLimits (tensorLeft F)] :
    Module.Flat Λ (Φ.sheafFiber.obj F : ModuleCat.{w} Λ) := by
  refine (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).mpr ?_
  -- Tensoring a module `M` with the stalk is the stalk of `F ⊗ M`, for the constant sheaf `M`.
  have : PreservesFiniteLimits
      (constantSheaf J (ModuleCat.{w} Λ) ⋙ tensorLeft F ⋙ Φ.sheafFiber) := inferInstance
  exact preservesFiniteLimits_of_natIso <|
    Functor.isoWhiskerLeft (constantSheaf J _)
        (Functor.Monoidal.commTensorLeft Φ.sheafFiber F).symm ≪≫
      Functor.isoWhiskerRight (Φ.sheafFiberConstantSheafNatIso (ModuleCat.{w} Λ))
        (tensorLeft (Φ.sheafFiber.obj F)) ≪≫ Functor.leftUnitor _

/-- If the stalk at `Φ` of a sheaf of `Λ`-modules `F` is flat, then tensoring with `F` sends
monomorphisms of sheaves to morphisms whose stalks at `Φ` are monomorphisms. -/
theorem mono_sheafFiber_map_whiskerLeft {F G H : Sheaf J (ModuleCat.{w} Λ)}
    (h : Module.Flat Λ (Φ.sheafFiber.obj F : ModuleCat.{w} Λ)) (g : G ⟶ H) [Mono g] :
    Mono (Φ.sheafFiber.map (F ◁ g)) := by
  have := (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).mp h
  exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff (((Functor.mapArrowFunctor _ _).mapIso
    (Functor.Monoidal.commTensorLeft Φ.sheafFiber F)).app (Arrow.mk g))).1
      (inferInstanceAs (Mono ((tensorLeft (Φ.sheafFiber.obj F)).map (Φ.sheafFiber.map g))))

end GrothendieckTopology.Point

/-- **Flatness is tested on stalks.** For a conservative family of points `P` of the site,
tensoring with a sheaf of `Λ`-modules `F` preserves finite limits if and only if the stalks of `F`
at the points of `P` are flat `Λ`-modules. -/
theorem ObjectProperty.IsConservativeFamilyOfPoints.preservesFiniteLimits_tensorLeft_iff
    {P : ObjectProperty (GrothendieckTopology.Point.{w} J)} (hP : P.IsConservativeFamilyOfPoints)
    (F : Sheaf J (ModuleCat.{w} Λ)) :
    PreservesFiniteLimits (tensorLeft F) ↔
      ∀ Φ : GrothendieckTopology.Point.{w} J, P Φ →
        Module.Flat Λ (Φ.sheafFiber.obj F : ModuleCat.{w} Λ) := by
  refine ⟨fun _ Φ _ ↦ Φ.flat_sheafFiber_obj F, fun h ↦ ?_⟩
  have : (tensorLeft F).PreservesMonomorphisms := ⟨fun g _ ↦
    ((hP.jointlyReflectMonomorphisms (ModuleCat.{w} Λ)).mono_iff _).2 fun Φ ↦
      Φ.obj.mono_sheafFiber_map_whiskerLeft (h _ Φ.property) g⟩
  exact Functor.preservesFiniteLimits_of_preservesMonomorphisms _

end CategoryTheory
