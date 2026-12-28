/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.InternalHom.DerivedComplete

/-!
# Derived completeness of sheaf internal Hom sections

The comparison with the presheaf internal Hom identifies sections over `U` by a linear
equivalence. We transfer derived completeness across this equivalence.

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015),
  Lemma 3.4.11. This is the analogue for sections of the ordinary internal Hom.
  The lemma in the paper concerns complexes.
-/

public section

open CategoryTheory MonoidalClosed Opposite
open TauCeti
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace SheafOfModules

variable {C : Type u} [SmallCategory C]
  {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}} (M N : SheafOfModules.{u} (ringCatSheaf R)) (U : C)

/-- If the sections of `N` over every arrow `V ⟶ U` are derived complete for the extension
of `I` along restriction, the sections of the sheaf internal Hom `𝓗om(M, N)` over `U` are
derived `I`-complete for every sheaf of modules `M`. -/
lemma isDerivedComplete_ihom {I : Ideal (R.obj.obj (op U))}
    (h : ∀ {V : C} (g : V ⟶ U),
      IsDerivedComplete (I.map (R.obj.map g.op).hom) (N.val.obj (op V))) :
    IsDerivedComplete I (((ihom M).obj N).val.obj (op U)) := by
  let e := ((PresheafOfModules.evaluation _ (op U)).mapIso
    ((ihomCompForgetIso M).app N)).toLinearEquiv
  exact (PresheafOfModulesOfCommRing.isDerivedComplete_ihom M.val N.val U h).of_linearEquiv e.symm

end SheafOfModules
