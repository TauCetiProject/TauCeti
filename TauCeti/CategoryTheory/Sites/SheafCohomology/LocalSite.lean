/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution

/-!
# Positive-degree cohomology on local sites

Local effacement kills a positive-degree class when its equalizer sieve covers the terminal
object. On a local site that sieve is maximal, so the class is zero.
-/

public section

open CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.IsLocalSite] [HasSheafify J AddCommGrpCat.{v}]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]

/-- All positive-degree cohomology of an abelian sheaf on a local site vanishes. -/
theorem subsingleton_H_succ_of_isLocalSite (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) :
    Subsingleton (H F (n + 1)) := by
  let q := F.cohomologyPresheaf (n + 1)
  have h : Subsingleton (q.obj (op (⊤_ C))) := by
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have hT := GrothendieckTopology.IsLocalSite.eq_top_of_mem _
      ((injectiveResolution F).cohomologyPresheaf_equalizerSieve_zero_mem n x)
    exact (Presheaf.equalizerSieve_eq_top_iff (F := q) x 0).mp hT
  let e := (F.cohomologyPresheafObjIsoH (n + 1) terminalIsTerminal).addCommGroupIsoToAddEquiv
  exact ⟨fun x y ↦ e.symm.injective (h.elim _ _)⟩

end CategoryTheory.Sheaf
