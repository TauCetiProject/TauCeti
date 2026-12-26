/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FilteredColimits
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

/-!
# Algebraic `K₁` of a filtered colimit of rings

A class in `K₁` of a filtered colimit of rings, not necessarily commutative, is represented by an
invertible matrix of some finite size. That matrix comes from an invertible matrix over a ring of
the diagram, so the class comes from `K₁` of that ring.

## Main results

* `CategoryTheory.Limits.IsColimit.exists_algebraicK1_lift`: every element of `K₁` of the colimit
  comes from a stage.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter III, §1, for `K₁` of a
  ring.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

universe v u

namespace CategoryTheory.Limits.IsColimit

variable {J : Type v} [SmallCategory J] [IsFiltered J] {F : J ⥤ RingCat.{max v u}} {c : Cocone F}

/-- Every class in `K₁` of a filtered colimit of rings comes from `K₁` of some stage. -/
theorem exists_algebraicK1_lift (hc : IsColimit c) (x : AlgebraicK1 c.pt) :
    ∃ (i : J) (y : AlgebraicK1 (F.obj i)), AlgebraicK1.map (c.ι.app i).hom y = x := by
  obtain ⟨n, a, rfl⟩ := AlgebraicK1.exists_mk x
  obtain ⟨i, b, hb⟩ := hc.mapCoconeSemiRing.exists_generalLinearGroup_lift a
  exact ⟨i, .mk (F.obj i) n b, (AlgebraicK1.map_mk (c.ι.app i).hom n b).trans
    congr(AlgebraicK1.mk c.pt n $hb)⟩

end CategoryTheory.Limits.IsColimit
