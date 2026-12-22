/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Ext.Comparison
public import TauCeti.Algebra.Category.FGModuleCat.Projective
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.Stalk

/-!
# Orthogonality of stalks of finitely generated modules

Over a left Noetherian ring, vanishing of positive extensions between two finite modules
can be tested on all nonzero shifts of their stalks in the unbounded derived category of
all modules.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Abelian DerivedCategory

universe u v w

attribute [local instance] hasExt_of_enoughProjectives

variable {A : Type u} [Ring A] [IsNoetherianRing A]

/-- Positive Ext vanishing in finite modules is equivalent to orthogonality of the stalks
in every nonzero degree. -/
theorem subsingleton_singleFunctor_shift_iff [Small.{w} A]
    [HasDerivedCategory.{v} (ModuleCat.{w} A)] (M N : FGModuleCat.{w} A) :
    (∀ n : ℤ, n ≠ 0 → Subsingleton ((singleFunctor (ModuleCat.{w} A) 0).obj M.obj ⟶
      ((singleFunctor (ModuleCat.{w} A) 0).obj N.obj)⟦n⟧)) ↔
    ∀ i : ℕ, Subsingleton (Ext.{w} M N (i + 1)) :=
  (Abelian.subsingleton_singleFunctor_shift_iff M.obj N.obj).trans
    (forall_congr' fun i ↦ (extLinearEquiv ℤ M N (i + 1)).toEquiv.subsingleton_congr.symm)

end FGModuleCat
