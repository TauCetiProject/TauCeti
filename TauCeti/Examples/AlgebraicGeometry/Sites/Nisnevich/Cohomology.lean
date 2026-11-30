/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Affine
import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Henselian
import TauCeti.CategoryTheory.Sites.SheafCohomology.LocalSite

/-!
# Checks for small Nisnevich cohomology

Every abelian sheaf on the small Nisnevich site of a henselian local spectrum, and in particular of
a field, has zero cohomology in each positive degree.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.Examples

example (R : CommRingCat.{u}) [HenselianLocalRing R]
    (F : Sheaf (Spec R).smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ) :
    Subsingleton (Sheaf.H F (n + 1)) :=
  inferInstance

-- The field case of SchemeAndStackFoundations §2.12.
example (k : Type u) [Field k]
    (F : Sheaf (Spec (.of k)).smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ) :
    Subsingleton (Sheaf.H F (n + 1)) :=
  inferInstance

end TauCeti.Examples
