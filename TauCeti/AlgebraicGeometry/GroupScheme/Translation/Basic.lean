/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-!
# Translations of a group scheme

Left translation `y ↦ x * y` by a global point `x` of a group scheme `G` over `S` is an
automorphism of `G` (`TauCeti.leftTranslation x`), so it is a homeomorphism of the underlying
space of `G`.

## Main declarations

* `TauCeti.GroupScheme.isHomeomorph_mulLeft_left`: left translation by a global point is a
  homeomorphism of the underlying space.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

/-- Left translation by a global point of a group scheme is a homeomorphism of the underlying
space. -/
theorem isHomeomorph_mulLeft_left (x : 𝟙_ (Over S) ⟶ G) :
    IsHomeomorph (MonObj.mulLeft x).left := by
  let e := Scheme.homeoOfIso ((Over.forget S).mapIso (leftTranslation x))
  have he : ⇑e = (MonObj.mulLeft x).left := by
    simp [e, leftTranslation_hom]
  exact he ▸ e.isHomeomorph

end TauCeti.GroupScheme
