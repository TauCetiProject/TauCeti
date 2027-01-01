/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic

/-!
# Stalks of modules over the sheaf of holomorphic functions

Let `𝒪` be the sheaf of holomorphic functions on a complex manifold `X`. The stalk at `x` of a sheaf
of `𝒪`-modules is a module over the ring `𝒪_x` of germs of holomorphic functions at `x`.

## Main declarations

* `TauCeti.holomorphicStructureSheaf.instModuleStalk`: the module structure on the stalks.
-/

public noncomputable section

open TauCeti.SheafOfModules (ringCatSheaf)

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

open TopCat.Presheaf in
/-- The stalks of an `𝒪`-module are modules over the rings of germs of holomorphic functions. This
is `SheafOfModules.stalkModule`, which instance search does not find for `TopCat.of X`. -/
instance holomorphicStructureSheaf.instModuleStalk
    (M : SheafOfModules.{0} (ringCatSheaf (holomorphicStructureSheaf I X))) (x : TopCat.of X) :
    Module ↑(stalk (C := CommRingCat.{0}) (holomorphicStructureSheaf I X).obj x)
      ↑(stalk M.val.presheaf x) :=
  SheafOfModules.stalkModule (R := holomorphicStructureSheaf I X) M x

end TauCeti
