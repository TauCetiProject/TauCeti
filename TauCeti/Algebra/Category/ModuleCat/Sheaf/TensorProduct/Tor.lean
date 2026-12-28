/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Basic

/-!
# Tor sheaves of finite locally free modules

Let `R` be a sheaf of commutative rings on a small site with pullbacks, and let `F` and `G` be
sheaves of `R`-modules. If `F` or `G` is finite locally free, then `Tor_n(F, G)` vanishes for
`n > 0` (`SheafOfModules.isZero_derivedTor_succ_of_isFiniteLocallyFree_left`,
`SheafOfModules.isZero_derivedTor_succ_of_isFiniteLocallyFree_right`), because finite locally free
modules are flat.
-/

public section

universe u w

open CategoryTheory Limits

namespace TauCeti.SheafOfModules

open _root_.SheafOfModules

variable {C : Type u} [SmallCategory C] [HasPullbacks C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X, (J.over X).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}} [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]

/-- `Tor_{n+1}(F, G)` vanishes if `F` is finite locally free. -/
lemma _root_.SheafOfModules.isZero_derivedTor_succ_of_isFiniteLocallyFree_left
    {F : SheafOfModules.{u} (ringCatSheaf R)} (hF : isFiniteLocallyFree (ringCatSheaf R) F)
    (G : SheafOfModules.{u} (ringCatSheaf R)) (n : ℕ) :
    IsZero (((derivedTor _ (n + 1)).obj F).obj G) :=
  have := preservesLimits_tensorLeft_of_isFiniteLocallyFree F hF
  isZero_derivedTor_succ_of_flat_left F G n

/-- `Tor_{n+1}(F, G)` vanishes if `G` is finite locally free. -/
lemma _root_.SheafOfModules.isZero_derivedTor_succ_of_isFiniteLocallyFree_right
    (F : SheafOfModules.{u} (ringCatSheaf R)) {G : SheafOfModules.{u} (ringCatSheaf R)}
    (hG : isFiniteLocallyFree (ringCatSheaf R) G) (n : ℕ) :
    IsZero (((derivedTor _ (n + 1)).obj F).obj G) :=
  have := preservesLimits_tensorLeft_of_isFiniteLocallyFree G hG
  isZero_derivedTor_succ_of_flat_right F G n

end TauCeti.SheafOfModules
